/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolSequenceStability
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwiseSpectralBasis
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding

/-!
# Varying-bond sequence stability of fusion-category action `L`-matrices

Establishes normal-tensor gauge uniqueness and varying-bond sequence convergence for single-block
action `L`-matrices under arbitrary finite fusion-category MPO symmetries with arbitrary fusion
multiplicities `N_{ab}^c ∈ ℕ` and arbitrary action multiplicities `m_a ∈ ℕ`:

1. `singleBlockLSymbolGaugeEquiv_of_isNormal_exact_decompositions`: any two exact biorthogonal
   action decompositions on the same normal tensor `A` (`D > 0`) have gauge-equivalent
   `singleBlockActionLMatrix`.
2. `eventually_exists_regauged_actionLMatrix_tendsto_of_tendsto_unital`: along any convergent
   sequence `B n → b` of unital normal tensors of constant bond dimension `k` carrying exact action
   maps `(VA n, WA n)` and stationary densities `σ n → τ`, if `Kraus.transferMap b` has simple
   eigenvalue `1` with non-unit spectrum inside the open unit disk and the stationary-support
   compression `C = Kᴴ b K` is gauge-phase equivalent to a normal tensor `A` (of bond dimension `D`)
   with exact action maps `(VA₀, WA₀)`, then there exist invertible action gauges
   `G : ℕ → ∀ a, GL (Fin (m a)) ℂ` such that the regauged `singleBlockActionLMatrix` of `B n`
   converges entrywise to `singleBlockActionLMatrix WF VA₀ WA₀`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Sections 3 and 5 (lines 593–605 and
1551); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, Section II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.MixedTransferSpectrum TNLean.MPS.LSymbolSpectralReduction
open TNLean.MPS.LSymbolSequenceStability
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

/-! ### Normal-tensor gauge uniqueness for exact single-block action decompositions -/

section NormalUniqueness

private theorem mpoEvalWord_eq_krausEvalWord_zip {α : Type*} {D : ℕ}
    (M : MPTensor (α × α) (Fin D)) : ∀ (u v : List α), u.length = v.length →
      MPOTensor.evalWord M u v = Kraus.evalWord M (List.zip u v)
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    simp only [MPOTensor.evalWord, List.zip_cons_cons, Kraus.evalWord_cons,
      mpoEvalWord_eq_krausEvalWord_zip M u v (Nat.succ.inj h)]

private theorem evalWord_intertwine_left {α : Type*} {D₁ D₂ : ℕ}
    (B : MPTensor α (Fin D₁)) (C : MPTensor α (Fin D₂)) (P : Matrix (Fin D₂) (Fin D₁) ℂ)
    (h : ∀ i, P * B i = C i * P) : ∀ w : List α, P * Kraus.evalWord B w = Kraus.evalWord C w * P
  | [] => by simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | i :: w => by
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, h i]
    rw [Matrix.mul_assoc, evalWord_intertwine_left B C P h w, ← Matrix.mul_assoc]

private theorem assocInvMatrix_mul_evalWord_actTensor_mulTensor'
    {α : Type*} [Fintype α] {D₁ D₂ D₃ : ℕ} (M : MPTensor (α × α) (Fin D₁))
    (N : MPTensor (α × α) (Fin D₂)) (A : MPTensor α (Fin D₃)) (w : List α) :
    mulTensorAssocInvMatrix D₁ D₂ D₃ * Kraus.evalWord (actTensor (mulTensor M N) A) w =
      Kraus.evalWord (actTensor M (actTensor N A)) w * mulTensorAssocInvMatrix D₁ D₂ D₃ :=
  evalWord_intertwine_left _ _ _ (assocInvMatrix_mul_actTensor_mulTensor M N A) w

private theorem evalWord_sandwiched_of_isBiorthogonal {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {D' : ι → ℕ} {B : MPTensor α (Fin D)} {C : ∀ i, MPTensor α (Fin (D' i))}
    {V : ∀ i, Matrix (Fin (D' i)) (Fin D) ℂ} {W : ∀ i, Matrix (Fin D) (Fin (D' i)) ℂ}
    (h : IsBiorthogonalDecomposition B C V W) (i j : ι) {w : List α} (hw : w ≠ []) :
    V i * Kraus.evalWord B w * W j =
      if hij : i = j then hij ▸ Kraus.evalWord (C i) w else 0 := by
  rw [h.evalWord w hw, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single i]
  · calc V i * (W i * Kraus.evalWord (C i) w * V i) * W j
        = (V i * W i) * Kraus.evalWord (C i) w * (V i * W j) := by simp only [Matrix.mul_assoc]
      _ = Kraus.evalWord (C i) w * (V i * W j) := by rw [h.retract i, Matrix.one_mul]
      _ = if hij : i = j then hij ▸ Kraus.evalWord (C i) w else 0 := by
          split_ifs with hij
          · subst hij; rw [h.retract i, Matrix.mul_one]
          · rw [h.orthogonal i j hij, Matrix.mul_zero]
  · intro k _ hki
    calc V i * (W k * Kraus.evalWord (C k) w * V k) * W j
        = (V i * W k) * Kraus.evalWord (C k) w * (V k * W j) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h.orthogonal i k hki.symm, Matrix.zero_mul, Matrix.zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Multiplicity-gauge regauging of an exact single-block biorthogonal action decomposition by
`G : ∀ a, GL (Fin (m a)) ℂ` produces another exact single-block biorthogonal action
decomposition. -/
theorem regauge_singleBlock_isBiorthogonal {r d D : ℕ} {χ : Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : MPSTensor d D}
    {VA : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a))
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (a : Fin r) :
    IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (fun i ↦ ∑ i', (G a : Matrix _ _ ℂ) i i' • VA a i')
      (fun k ↦ ∑ k', (((G a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA a k') := by
  have h := IsBiorthogonalDecomposition.blockMultGauge (D := fun _ : Fin 1 ↦ D)
    (M := fun c _ _ ↦ m c) (O := O) (A := fun _ ↦ A)
    (VA := fun c _ _ ↦ VA c) (WA := fun c _ _ ↦ WA c)
    (fun c _ ↦ singleBlockBiorthogonal (hAct c)) (fun c _ _ ↦ G c) a 0
  refine ⟨fun i ↦ h.retract ⟨0, i⟩,
    fun i j hij ↦ h.orthogonal ⟨0, i⟩ ⟨0, j⟩ (fun h' ↦ hij (by simpa using h')),
    fun p ↦ by rw [h.letter p, Fintype.sum_sigma, Fin.sum_univ_one]; rfl⟩

/-- **Normal-tensor gauge uniqueness for exact single-block action decompositions:** any two exact
biorthogonal action decompositions `(VA, WA)` and `(VA', WA')` of `O_a · A` onto `m_a` copies of a
normal tensor `A` (`D > 0`) have gauge-equivalent `singleBlockActionLMatrix`.
Source: GLM23, `arXiv:2203.12563v3`, lines 593–605. -/
theorem singleBlockLSymbolGaugeEquiv_of_isNormal_exact_decompositions
    {r d D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A : MPSTensor d D} (hA : Kraus.IsNormal A) (hD : 0 < D)
    {VA VA' : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA WA' : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hAct : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA a) (WA a))
    (hAct' : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA' a) (WA' a)) :
    SingleBlockLSymbolGaugeEquiv
      (singleBlockActionLMatrix WF VA' WA') (singleBlockActionLMatrix WF VA WA) := by
  classical
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rcases hA with ⟨L, hLpos, hLinj⟩
  have hA' : Kraus.IsNormal A := ⟨L, hLpos, hLinj⟩
  obtain ⟨σ, hw_ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective hD.ne'
    (isNBlkInjective_mul_of_isNBlkInjective A (by norm_num : 0 < 2) hLinj)
  let w : List (Fin d) := List.ofFn σ
  let w₁ : List (Fin d) := w.take L
  let w₂ : List (Fin d) := w.drop L
  have hw_len : w.length = 2 * L := List.length_ofFn
  have hw₁_ne : w₁ ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0
    simp only [w₁, List.length_take, hw_len, List.length_nil] at this; omega
  have hw₂_ne : w₂ ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0
    simp only [w₂, List.length_drop, hw_len, List.length_nil] at this; omega
  have hw_eq : w₁ ++ w₂ = w := List.take_append_drop L w
  let Gmat : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ :=
    fun a i i' ↦ (D : ℂ)⁻¹ * Matrix.trace (VA' a i * WA a i')
  let Hmat : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ :=
    fun a i' i ↦ (D : ℂ)⁻¹ * Matrix.trace (VA a i' * WA' a i)
  have hScalar : ∀ S : Matrix (Fin D) (Fin D) ℂ, (∀ p, S * A p = A p * S) →
      S = ((D : ℂ)⁻¹ * Matrix.trace S) • 1 := fun S hS ↦ by
    obtain ⟨z, hz⟩ := hA'.eq_smul_one_of_commute hS
    rw [hz, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    congr 1; field_simp [hDne]
  have hCrossG : ∀ a i i', VA' a i * WA a i' = Gmat a i i' • (1 : Matrix (Fin D) (Fin D) ℂ) :=
    fun a i i' ↦ hScalar _ fun p ↦ ((hAct' a).cross_intertwines (hAct a) i i' p).symm
  have hCrossH : ∀ a i' i, VA a i' * WA' a i = Hmat a i' i • (1 : Matrix (Fin D) (Fin D) ℂ) :=
    fun a i' i ↦ hScalar _ fun p ↦ ((hAct a).cross_intertwines (hAct' a) i' i p).symm
  have hGH : ∀ a, Gmat a * Hmat a = 1 := fun a ↦ by
    ext i j
    have hw_ne' : w ≠ [] := by rw [← hw_eq]; simp [hw₁_ne]
    have hword : VA' a i * Kraus.evalWord (actTensor (O a) A) w * WA' a j =
        (if i = j then (1 : ℂ) else 0) • Kraus.evalWord A w := by
      rw [evalWord_sandwiched_of_isBiorthogonal (hAct' a) i j hw_ne']; split_ifs <;> simp
    have hword2 : VA' a i * Kraus.evalWord (actTensor (O a) A) w * WA' a j =
        (∑ k : Fin (m a), Gmat a i k * Hmat a k j) • Kraus.evalWord A w := by
      rw [(hAct a).evalWord w hw_ne', Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (VA' a i) (WA a k), hCrossG, Matrix.smul_mul, Matrix.one_mul,
          hCrossH, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm]
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      smul_left_injective ℂ hw_ne (hword2.symm.trans hword)
  have hHG : ∀ a, Hmat a * Gmat a = 1 := fun a ↦
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (m a)))).mp (hGH a)
  let G : ∀ a : Fin r, GL (Fin (m a)) ℂ := fun a ↦ ⟨Gmat a, Hmat a, hGH a, hHG a⟩
  let Vt : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ :=
    fun a i ↦ ∑ i', (G a : Matrix _ _ ℂ) i i' • VA a i'
  let Wt : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ :=
    fun a k ↦ ∑ k', (((G a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) k' k • WA a k'
  have hActT := regauge_singleBlock_isBiorthogonal hAct G
  have hCrossVW : ∀ a i j, VA' a i * Wt a j = if i = j then 1 else 0 := fun a i j ↦ by
    simp only [Wt, Matrix.mul_sum, Matrix.mul_smul, hCrossG, smul_smul, ← Finset.sum_smul]
    change (∑ k, Hmat a k j * Gmat a i k) • (1 : Matrix _ _ ℂ) = _
    rw [show ∑ k, Hmat a k j * Gmat a i k = if i = j then 1 else 0 by
      simpa only [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
        congrFun (congrFun (hGH a) i) j]; split_ifs <;> simp
  have hCrossWV : ∀ a i j, Vt a i * WA' a j = if i = j then 1 else 0 := fun a i j ↦ by
    simp only [Vt, Matrix.sum_mul, Matrix.smul_mul, hCrossH, smul_smul, ← Finset.sum_smul]
    change (∑ k, Gmat a i k * Hmat a k j) • (1 : Matrix _ _ ℂ) = _
    rw [show ∑ k, Gmat a i k * Hmat a k j = if i = j then 1 else 0 by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hGH a) i) j]
    split_ifs <;> simp
  have hVA'_eq : ∀ (x : Fin r) (p : Fin (m x)) (u : List (Fin d)), u ≠ [] →
      VA' x p * Kraus.evalWord (actTensor (O x) A) u =
        Vt x p * Kraus.evalWord (actTensor (O x) A) u := fun x p u hu ↦ by
    rw [(hActT x).evalWord u hu, Matrix.mul_sum, Finset.sum_eq_single p]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCrossVW, ite_eq_left rfl, Matrix.one_mul,
        ← evalWord_intertwine_left _ _ _ ((hActT x).analysis_mul_letter p) u,
        (hActT x).evalWord u hu]
    · intro q _ hqp
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hCrossVW, ite_eq_right hqp.symm, Matrix.zero_mul,
        Matrix.zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hWA'_eq : ∀ (x : Fin r) (q : Fin (m x)) (u : List (Fin d)), u ≠ [] →
      Kraus.evalWord (actTensor (O x) A) u * WA' x q =
        Kraus.evalWord (actTensor (O x) A) u * Wt x q := fun x q u hu ↦ by
    rw [(hActT x).evalWord u hu, Matrix.sum_mul, Finset.sum_eq_single q]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hCrossWV, ite_eq_left rfl, Matrix.mul_one,
        evalWord_intertwine_left _ _ _ (fun i ↦ ((hActT x).letter_mul_synthesis q i).symm) u,
        (hActT x).evalWord u hu]
    · intro p _ hpq
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hCrossWV, ite_eq_right hpq, Matrix.mul_zero,
        Matrix.mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨G, ?_⟩
  rw [← singleBlockActionLMatrix_regauge WF VA WA G]
  funext a b; ext ⟨z, i, j⟩ ⟨c, k, μ⟩; obtain rfl : z = 0 := Fin.eq_zero z
  let Sseq := sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
    (fun a _ _ ↦ Vt a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩
  let Sseq' := sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
    (fun a _ _ ↦ VA' a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩
  let Sfus := fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
    WF (fun a _ _ ↦ Wt a) a b 0 ⟨⟨c, μ⟩, ⟨0, k⟩⟩
  let Sfus' := fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
    WF (fun a _ _ ↦ WA' a) a b 0 ⟨⟨c, μ⟩, ⟨0, k⟩⟩
  have hSseq_eq : Sseq' * Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁ =
      Sseq * Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁ := by
    have hinner : idKron (χ a) (VA' b j) *
          Kraus.evalWord (actTensor (O a) (actTensor (O b) A)) w₁ =
        idKron (χ a) (Vt b j) * Kraus.evalWord (actTensor (O a) (actTensor (O b) A)) w₁ := by
      rw [(List.ofFn_get w₁).symm, evalWord_actTensor, idKron_mul_submatrix_sum,
        idKron_mul_submatrix_sum]
      refine congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix _ _) (Finset.sum_congr rfl fun t _ ↦ ?_)
      rw [hVA'_eq b j (List.ofFn t) (fun h0 ↦ hw₁_ne (List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length h0; simpa using this)))]
    have hcomm : idKron (χ a) (Vt b j) * Kraus.evalWord (actTensor (O a) (actTensor (O b) A)) w₁ =
        Kraus.evalWord (actTensor (O a) A) w₁ * idKron (χ a) (Vt b j) :=
      evalWord_intertwine_left _ _ _ (fun p ↦ by
        rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
        have hlet : ∀ q, Vt b j * actTensor (O b) A q = A q * Vt b j :=
          (hActT b).analysis_mul_letter j
        simp only [hlet]) w₁
    calc Sseq' * Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁
        = VA' a i * (idKron (χ a) (VA' b j) *
            Kraus.evalWord (actTensor (O a) (actTensor (O b) A)) w₁) *
            mulTensorAssocInvMatrix (χ a) (χ b) D := by
          simp only [Sseq', sequentialActionAnalysis, Matrix.mul_assoc]
          rw [assocInvMatrix_mul_evalWord_actTensor_mulTensor']
      _ = (VA' a i * Kraus.evalWord (actTensor (O a) A) w₁) *
            idKron (χ a) (Vt b j) * mulTensorAssocInvMatrix (χ a) (χ b) D := by
          rw [hinner, hcomm]; simp only [Matrix.mul_assoc]
      _ = Vt a i * (idKron (χ a) (Vt b j) *
            Kraus.evalWord (actTensor (O a) (actTensor (O b) A)) w₁) *
            mulTensorAssocInvMatrix (χ a) (χ b) D := by
          rw [hVA'_eq a i w₁ hw₁_ne, Matrix.mul_assoc (Vt a i), ← hcomm]
      _ = Sseq * Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁ := by
          simp only [Sseq, sequentialActionAnalysis, Matrix.mul_assoc]
          rw [← assocInvMatrix_mul_evalWord_actTensor_mulTensor']
  have hSfus_eq : Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₂ * Sfus' =
      Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₂ * Sfus := by
    have hkinter : Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₂ *
          kronId (WF a b c μ) D =
        kronId (WF a b c μ) D * Kraus.evalWord (actTensor (O c) A) w₂ :=
      (evalWord_intertwine_left _ _ _ (fun p ↦ by
        rw [actTensor_apply, actTensor_apply, kronId_mul_submatrix_sum, submatrix_sum_mul_kronId]
        refine congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix _ _)
          (Finset.sum_congr rfl fun q _ ↦ ?_)
        have hFpq : mulTensor (O a) (O b) (p, q) * WF a b c μ = WF a b c μ * O c (p, q) := by
          rw [(hF a b).letter (p, q), Matrix.sum_mul, Finset.sum_eq_single ⟨c, μ⟩]
          · rw [Matrix.mul_assoc, (hF a b).retract ⟨c, μ⟩, Matrix.mul_one]
          · intro x _ hx; rw [Matrix.mul_assoc, (hF a b).orthogonal x ⟨c, μ⟩ hx, Matrix.mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hFpq]) w₂).symm
    simp only [Sfus', Sfus, fusionThenActionSynthesis, ← Matrix.mul_assoc, hkinter]
    rw [Matrix.mul_assoc, hWA'_eq c k w₂ hw₂_ne, ← Matrix.mul_assoc]
  have hval : ∀ {V₁ : ∀ x, Fin (m x) → Matrix (Fin D) (Fin (χ x * D)) ℂ}
      {W₁ : ∀ x, Fin (m x) → Matrix (Fin (χ x * D)) (Fin D) ℂ}
      (h₁ : ∀ x, IsBiorthogonalDecomposition (actTensor (O x) A) (fun _ : Fin (m x) ↦ A)
        (V₁ x) (W₁ x)),
      sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
          (fun a _ _ ↦ V₁ a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ *
        Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w *
        fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
          WF (fun a _ _ ↦ W₁ a) a b 0 ⟨⟨c, μ⟩, ⟨0, k⟩⟩ =
        singleBlockActionLMatrix WF V₁ W₁ a b ⟨0, i, j⟩ ⟨c, k, μ⟩ • Kraus.evalWord A w := by
    intro V₁ W₁ h₁
    have hbi := sequentialAction_isBiorthogonal (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
      (fun a _ _ ↦ V₁ a) (fun a _ _ ↦ W₁ a) (fun x _ ↦ singleBlockBiorthogonal (h₁ x)) a b 0
    have hinter := evalWord_intertwine_left _ _ _ (hbi.analysis_mul_letter ⟨⟨0, j⟩, ⟨0, i⟩⟩) w
    have hcr := actionLMatrix_cross (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
      VF WF (fun a _ _ ↦ V₁ a) (fun a _ _ ↦ W₁ a) hF
      (fun x _ ↦ singleBlockBiorthogonal (h₁ x)) (fun _ ↦ hA') (fun _ ↦ hD)
      a b 0 0 ⟨0, i, j⟩ ⟨c, k, μ⟩
    rw [hinter, Matrix.mul_assoc,
      show sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
            (fun a _ _ ↦ V₁ a) a b 0 ⟨⟨0, j⟩, ⟨0, i⟩⟩ *
          fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
            WF (fun a _ _ ↦ W₁ a) a b 0 ⟨⟨c, μ⟩, ⟨0, k⟩⟩ =
          singleBlockActionLMatrix WF V₁ W₁ a b ⟨0, i, j⟩ ⟨c, k, μ⟩ • (1 : Matrix _ _ ℂ) from hcr,
      Matrix.mul_smul, Matrix.mul_one]
  refine smul_left_injective ℂ hw_ne ?_
  change singleBlockActionLMatrix WF VA' WA' a b ⟨0, i, j⟩ ⟨c, k, μ⟩ • Kraus.evalWord A w =
    singleBlockActionLMatrix WF Vt Wt a b ⟨0, i, j⟩ ⟨c, k, μ⟩ • Kraus.evalWord A w
  rw [← hval hAct', ← hval hActT, ← hw_eq, Kraus.evalWord_append]
  have h1 : Sseq' * (Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁ *
        Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₂) * Sfus' =
      (Sseq' * Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₁) *
        (Kraus.evalWord (actTensor (mulTensor (O a) (O b)) A) w₂ * Sfus') := by
    simp only [Matrix.mul_assoc]
  rw [h1, hSseq_eq, hSfus_eq]; simp only [Matrix.mul_assoc]; rfl

end NormalUniqueness

/-! ### Varying-bond sequence convergence of action `L`-matrices -/

section FusionSequenceStability

private theorem tendsto_entry' {l m : Type*} {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (i : l) (j : m) : Tendsto (fun k ↦ A k i j) atTop (𝓝 (A₀ i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA i) j

private theorem tendsto_mul' {l m n : Type*} [Fintype m]
    {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ} {B : ℕ → Matrix m n ℂ} {B₀ : Matrix m n ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun k ↦ A k * B k) atTop (𝓝 (A₀ * B₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun r _ ↦ (tendsto_entry' hA i r).mul (tendsto_entry' hB r j)

private theorem tendsto_adj' {l m : Type*} {A : ℕ → Matrix l m ℂ} {A₀ : Matrix l m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) : Tendsto (fun k ↦ (A k)ᴴ) atTop (𝓝 A₀ᴴ) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (continuous_star.tendsto (A₀ j i)).comp (tendsto_entry' hA j i)

private theorem tendsto_tr' {m : Type*} [Fintype m] {A : ℕ → Matrix m m ℂ} {A₀ : Matrix m m ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) : Tendsto (fun k ↦ (A k).trace) atTop (𝓝 A₀.trace) :=
  tendsto_finsetSum _ fun i _ ↦ tendsto_entry' hA i i

private theorem tendsto_word' {α : Type*} {D : ℕ} {A : ℕ → MPTensor α (Fin D)}
    {A₀ : MPTensor α (Fin D)} (hA : Tendsto A atTop (𝓝 A₀)) :
    ∀ w : List α, Tendsto (fun k ↦ Kraus.evalWord (A k) w) atTop (𝓝 (Kraus.evalWord A₀ w))
  | [] => by simpa only [Kraus.evalWord_nil] using tendsto_const_nhds
  | a :: w => by simpa only [Kraus.evalWord_cons] using
      tendsto_mul' (tendsto_pi_nhds.mp hA a) (tendsto_word' hA w)

private theorem tendsto_act' {α : Type*} [Fintype α] {D₁ D : ℕ} (T : MPTensor (α × α) (Fin D₁))
    {A : ℕ → MPTensor α (Fin D)} {A₀ : MPTensor α (Fin D)} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ actTensor T (A k)) atTop (𝓝 (actTensor T A₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ by
    simp only [actTensor_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact tendsto_finsetSum _ fun x _ ↦
      tendsto_const_nhds.mul (tendsto_entry' (tendsto_pi_nhds.mp hA x) _ _)

private theorem tendsto_idKron' {D₁ m n : ℕ} {A : ℕ → Matrix (Fin m) (Fin n) ℂ}
    {A₀ : Matrix (Fin m) (Fin n) ℂ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun k ↦ idKron D₁ (A k)) atTop (𝓝 (idKron D₁ A₀)) :=
  tendsto_pi_nhds.mpr fun _ ↦ tendsto_pi_nhds.mpr fun _ ↦
    tendsto_const_nhds.mul (tendsto_entry' hA _ _)

private theorem tendsto_inv_of_isUnit_lim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℂ} {A₀ : Matrix ι ι ℂ}
    (hA : Tendsto A atTop (𝓝 A₀)) (hU : IsUnit A₀) :
    (∀ᶠ n in atTop, IsUnit (A n)) ∧ Tendsto (fun n ↦ (A n)⁻¹) atTop (𝓝 A₀⁻¹) := by
  have hdet_tend : Tendsto (fun n ↦ (A n).det) atTop (𝓝 A₀.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hA
  have hdet0 : A₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  refine ⟨(hdet_tend.eventually_ne hdet0).mono fun _ h ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h), ?_⟩
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq] using
    (hdet_tend.inv₀ hdet0).smul (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hA)

private theorem isNormal_of_gaugePhaseEquiv' {α : Type*} {D : ℕ}
    {A C : MPTensor α (Fin D)} (hA : Kraus.IsNormal A) (hG : GaugePhaseEquiv A C) :
    Kraus.IsNormal C := by
  obtain ⟨X, c, hc, hAC⟩ := hG
  have hsmul : Kraus.IsNormal (fun i ↦ c • A i) := by
    obtain ⟨L, hL, hInj⟩ := hA
    refine ⟨L, hL, eq_top_iff.mpr fun M _ ↦ Submodule.span_le.mpr ?_ (by
      rw [show Submodule.span ℂ _ = ⊤ from hInj]; trivial)⟩
    have hlen : ∀ w : List α,
        Kraus.evalWord (fun i ↦ c • A i) w = c ^ w.length • Kraus.evalWord A w := fun w ↦ by
      induction w with
      | nil => simp
      | cons a w ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, List.length_cons, pow_succ']
    rintro _ ⟨σ, rfl⟩
    change Kraus.evalWord A (List.ofFn σ) ∈ _
    rw [show Kraus.evalWord A (List.ofFn σ) =
        (c ^ L)⁻¹ • Kraus.evalWord (fun i ↦ c • A i) (List.ofFn σ) by
      rw [hlen, List.length_ofFn, smul_smul, inv_mul_cancel₀ (pow_ne_zero L hc), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  exact isNormal_of_gaugeEquiv hsmul ⟨X, fun i ↦ by rw [hAC i, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- For a unital tensor `A` with trace-one stationary adjoint density `ρ`, any exact single-block
biorthogonal action decomposition `(V, W)` of `actTensor T A` yields right fixed points `W μ` of
`Kraus.mixedMapLM (actTensor T A) A`, density-weighted left fixed points `ρ * V μ` of
`mixedAdjMapLM (actTensor T A) A`, and biorthogonal trace pairing `Tr((ρ * V μ) * W ν) = δ_{μν}`. -/
theorem fixedPoint_of_exact_action {d D χ m : ℕ} {T : MPOTensor d χ} {A : MPSTensor d D}
    (hAU : Kraus.IsUnital A) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρTr : ρ.trace = 1) (hρFix : Kraus.adjointMap A ρ = ρ)
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ} {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (hAct : IsBiorthogonalDecomposition (actTensor T A) (fun _ : Fin m ↦ A) V W) :
    (∀ μ, Kraus.mixedMapLM (actTensor T A) A (W μ) = W μ) ∧
    (∀ μ, mixedAdjMapLM (actTensor T A) A (ρ * V μ) = ρ * V μ) ∧
    (∀ μ ν, Matrix.trace ((ρ * V μ) * W ν) = if μ = ν then 1 else 0) := by
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_, fun μ ν ↦ ?_⟩
  · simp only [Kraus.mixedMapLM_apply]
    calc ∑ i, actTensor T A i * W μ * (A i)ᴴ
        = ∑ i, W μ * (A i * (A i)ᴴ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [hAct.letter_mul_synthesis μ i, Matrix.mul_assoc]
      _ = W μ * (∑ i, A i * (A i)ᴴ) := (Matrix.mul_sum _ _ _).symm
      _ = W μ := by rw [show ∑ i, A i * (A i)ᴴ = 1 from hAU, Matrix.mul_one]
  · simp only [mixedAdjMapLM_apply]
    calc ∑ i, (A i)ᴴ * (ρ * V μ) * actTensor T A i
        = ∑ i, ((A i)ᴴ * ρ * A i) * V μ := Finset.sum_congr rfl fun i _ ↦ by
            calc (A i)ᴴ * (ρ * V μ) * actTensor T A i
                = (A i)ᴴ * ρ * (V μ * actTensor T A i) := by simp only [Matrix.mul_assoc]
              _ = ((A i)ᴴ * ρ * A i) * V μ := by
                  rw [hAct.analysis_mul_letter μ i]; simp only [Matrix.mul_assoc]
      _ = (∑ i, (A i)ᴴ * ρ * A i) * V μ := (Matrix.sum_mul _ _ _).symm
      _ = ρ * V μ := by rw [show ∑ i, (A i)ᴴ * ρ * A i = ρ from hρFix]
  · rw [Matrix.mul_assoc]
    by_cases h : μ = ν
    · subst h; simp [hAct.retract μ, hρTr]
    · simp [hAct.orthogonal μ ν h, h]

private theorem li_of_tr_pair {p q m : ℕ} {U : Fin m → Matrix (Fin p) (Fin q) ℂ}
    {W : Fin m → Matrix (Fin q) (Fin p) ℂ}
    (h : ∀ μ ν, Matrix.trace (U μ * W ν) = if μ = ν then 1 else 0) :
    LinearIndependent ℂ U ∧ LinearIndependent ℂ W := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg μ ↦ ?_,
    Fintype.linearIndependent_iff.mpr fun g hg μ ↦ ?_⟩
  · have h0 := congrArg (fun X ↦ Matrix.trace (X * W μ)) hg
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum] at h0
    simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
  · have h0 := congrArg (fun X ↦ Matrix.trace (U μ * X)) hg
    rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.mul_sum, Matrix.trace_sum] at h0
    simpa only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h0

/-- **Core varying-bond sequence convergence of action `L`-matrices for general fusion categories:**
along any convergent sequence `B n → b` of unital normal MPS tensors of constant bond dimension `k`
carrying exact biorthogonal action decompositions `(VA n, WA n)` of multiplicities `m_a` and
stationary densities `σ n → τ`, if `Kraus.transferMap b` has simple eigenvalue `1` with non-unit
spectrum inside the open unit disk and the stationary-support compression `C = Kᴴ b K` is
gauge-phase equivalent to a normal tensor `A` (of bond dimension `D = E`) carrying exact action
maps `(VA₀, WA₀)`, then there exist invertible action-multiplicity gauges
`G : ℕ → ∀ a, GL (Fin (m a)) ℂ` such that
`regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))` converges
entrywise to `singleBlockActionLMatrix WF VA₀ WA₀`.
Source context: GLM23, `arXiv:2203.12563v3`, §5, line 1551; SPC11, §II.F.2. -/
theorem eventually_exists_regauged_actionLMatrix_tendsto_of_tendsto_unital
    {r d D k E : ℕ} [NeZero D] [NeZero k] {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} (hχ : ∀ a, 0 < χ a)
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ)
    (hActA : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A) (fun _ : Fin (m a) ↦ A)
      (VA₀ a) (WA₀ a))
    (B : ℕ → MPSTensor d k) (b : MPSTensor d k) (hB : Tendsto B atTop (𝓝 b))
    (hBnorm : ∀ n, Kraus.IsNormal (B n)) (hBU : ∀ n, Kraus.IsUnital (B n))
    (VA : ℕ → ∀ a, Fin (m a) → Matrix (Fin k) (Fin (χ a * k)) ℂ)
    (WA : ℕ → ∀ a, Fin (m a) → Matrix (Fin (χ a * k)) (Fin k) ℂ)
    (hActB : ∀ n a, IsBiorthogonalDecomposition (actTensor (O a) (B n)) (fun _ : Fin (m a) ↦ B n)
      (VA n a) (WA n a))
    (hbU : Kraus.IsUnital b)
    (hbDim : Module.finrank ℂ (Module.End.eigenspace (Kraus.transferMap b) 1) = 1)
    (hbSpec : ∀ z ∈ spectrum ℂ (Kraus.transferMap b), z ≠ 1 → ‖z‖ < 1)
    (σ : ℕ → Matrix (Fin k) (Fin k) ℂ)
    (hσTr : ∀ n, (σ n).trace = 1) (hσFix : ∀ n, Kraus.adjointMap (B n) (σ n) = σ n)
    (τ : Matrix (Fin k) (Fin k) ℂ) (hτ : τ.PosSemidef) (hτTr : τ.trace = 1)
    (hτFix : Kraus.adjointMap b τ = τ) (hστ : Tendsto σ atTop (𝓝 τ))
    (K : Matrix (Fin k) (Fin E) ℂ) (hK : K.IsIsometry) (hSupport : K * Kᴴ = hτ.supportProj)
    (C : MPSTensor d E) (hC : ∀ i, C i = Kᴴ * b i * K)
    (hDE : D = E) (hGauge : GaugePhaseEquiv A (hDE ▸ C)) :
    ∃ G : ℕ → ∀ a : Fin r, GL (Fin (m a)) ℂ,
      Tendsto (fun n ↦ regaugeSingleBlockLSymbols (G n)
          (singleBlockActionLMatrix WF (VA n) (WA n)))
        atTop (𝓝 (singleBlockActionLMatrix WF VA₀ WA₀)) := by
  classical
  subst hDE
  have hGauge' : GaugePhaseEquiv A C := hGauge
  have hDpos : 0 < D := NeZero.pos D
  have hkpos : 0 < k := NeZero.pos k
  have hKK : Kᴴ * K = 1 := hK
  obtain ⟨hinter, hinterAdj, hCU, hτC_pd, hτC_tr, hτC_fix, hKτ, _, _⟩ :=
    support_compression_properties b hbU hbDim hbSpec τ hτ hτTr hτFix K hK hSupport C hC
  let τC : Matrix (Fin D) (Fin D) ℂ := Kᴴ * τ * K
  obtain ⟨VC, WC, hActC, hLC_eq⟩ :=
    exists_exact_action_lMatrix_eq_of_gaugePhaseEquiv WF hActA hGauge'
  have hCnorm : Kraus.IsNormal C := isNormal_of_gaugePhaseEquiv' hA hGauge'
  have hCfix := fun a ↦ fixedPoint_of_exact_action hCU hτC_tr hτC_fix (hActC a)
  have hBfix := fun n a ↦ fixedPoint_of_exact_action (hBU n) (hσTr n) (hσFix n) (hActB n a)
  have hBsym : ∀ n a (N : ℕ), 0 < N →
      mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv (B n) s) = (m a : ℂ) • fun s ↦ mpv (B n) s := by
    intro n a N hN; ext s; rw [congrFun (mpo_mulVec_mpv (O a) (B n) N) s]
    have hne : (List.ofFn s) ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
    simp only [mpv, coeff, (hActB n a).evalWord _ hne, Matrix.trace_sum, Pi.smul_apply, smul_eq_mul]
    calc ∑ μ : Fin (m a), Matrix.trace (WA n a μ * Kraus.evalWord (B n) (List.ofFn s) * VA n a μ)
        = ∑ μ : Fin (m a), Matrix.trace (Kraus.evalWord (B n) (List.ofFn s)) :=
          Finset.sum_congr rfl fun μ _ ↦ by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hActB n a).retract μ, Matrix.one_mul]
      _ = (m a : ℂ) * Matrix.trace (Kraus.evalWord (B n) (List.ofFn s)) := by simp
  have hbsym : ∀ a (N : ℕ), 0 < N →
      mpo (O a) N *ᵥ (fun s : Fin N → Fin d ↦ mpv b s) = (m a : ℂ) • fun s ↦ mpv b s := by
    intro a N hN; ext s
    have hL : Tendsto (fun n ↦ (mpo (O a) N *ᵥ fun t ↦ mpv (B n) t) s) atTop
        (𝓝 ((mpo (O a) N *ᵥ fun t ↦ mpv b t) s)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum _ fun t _ ↦
        tendsto_const_nhds.mul (tendsto_tr' (tendsto_word' hB (List.ofFn t)))
    exact tendsto_nhds_unique (hL.congr fun n ↦ congrFun (hBsym n a N hN) s)
      (tendsto_const_nhds.mul (tendsto_tr' (tendsto_word' hB (List.ofFn s))))
  have hbsimple : (Kraus.transferMap b).charpoly.rootMultiplicity 1 = 1 :=
    simple_fixedEigenvalue_of_unital_positive (Kraus.transferMap b)
      (Kraus.isPositiveMap_mapLM b) (Kraus.map_one_of_isUnital b hbU) hbDim
  have hMb_mult : ∀ a, (Kraus.mixedMapLM (actTensor (O a) b) b).charpoly.rootMultiplicity 1 =
      m a := fun a ↦ by
    have : NeZero (χ a) := ⟨(hχ a).ne'⟩
    have h := mixedMapLM_actTensor_charpoly_rootMultiplicity_eq_mul (O a) b (m a)
      (fun N hN ↦ hbsym a N (by omega)) one_ne_zero
    rw [hbsimple, mul_one] at h; exact h
  let Lsupp : ∀ a, Fin (m a) → Matrix (Fin k) (Fin (χ a * k)) ℂ :=
    fun a μ ↦ K * (τC * VC a μ) * idKron (χ a) Kᴴ
  have hidK : ∀ a i, idKron (χ a) Kᴴ * actTensor (O a) b i =
      actTensor (O a) C i * idKron (χ a) Kᴴ := fun a i ↦ by
    rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    simp only [hinter]
  have hLsupp_fix : ∀ a μ, mixedAdjMapLM (actTensor (O a) b) b (Lsupp a μ) = Lsupp a μ := by
    intro a μ; simp only [mixedAdjMapLM_apply, Lsupp]
    calc ∑ i, (b i)ᴴ * (K * (τC * VC a μ) * idKron (χ a) Kᴴ) * actTensor (O a) b i
        = ∑ i, K * ((C i)ᴴ * (τC * VC a μ) * actTensor (O a) C i) * idKron (χ a) Kᴴ :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (b i)ᴴ K, hinterAdj i, hidK a i]; simp only [Matrix.mul_assoc]
      _ = K * (∑ i, (C i)ᴴ * (τC * VC a μ) * actTensor (O a) C i) * idKron (χ a) Kᴴ := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = K * (τC * VC a μ) * idKron (χ a) Kᴴ := by
          rw [← mixedAdjMapLM_apply, (hCfix a).2.1 μ]
  have hLsupp_li : ∀ a, LinearIndependent ℂ (Lsupp a) := fun a ↦
    (li_of_tr_pair (W := fun μ ↦ idKron (χ a) K * WC a μ * Kᴴ) fun ν μ ↦ by
      rw [show (K * (τC * VC a ν) * idKron (χ a) Kᴴ) * (idKron (χ a) K * WC a μ * Kᴴ) =
          ((K * (τC * VC a ν) * idKron (χ a) Kᴴ) * (idKron (χ a) K * WC a μ)) * Kᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm _ Kᴴ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Kᴴ K, hKK, Matrix.one_mul,
        ← Matrix.mul_assoc (idKron (χ a) Kᴴ) (idKron (χ a) K), idKron_mul, hKK, idKron_one,
        Matrix.one_mul, ← Matrix.mul_assoc τC, (hCfix a).2.2 ν μ]).1
  choose w₀ hw₀_fix hw₀_pair using fun a ↦
    exists_dual_rightFixedBasis_of_leftFixedBasis (actTensor (O a) b) b
      (hMb_mult a) (Lsupp a) (hLsupp_fix a) (hLsupp_li a)
  let Cmat : ∀ a, ℕ → Matrix (Fin (m a)) (Fin (m a)) ℂ :=
    fun a n μ ν ↦ Matrix.trace (Lsupp a μ * WA n a ν)
  have hconv_a : ∀ a,
      (∀ᶠ n in atTop, IsUnit (Cmat a n)) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, (Cmat a n)⁻¹ ν μ • WA n a ν) atTop (𝓝 (w₀ a μ))) ∧
      (∀ μ, Tendsto (fun n ↦ ∑ ν, Cmat a n μ ν • (σ n * VA n a ν)) atTop (𝓝 (Lsupp a μ))) := by
    intro a
    have hBact_tend := tendsto_act' (O a) hB
    let φa : Fin (m a) → (Matrix (Fin (χ a * k)) (Fin k) ℂ →ₗ[ℂ] ℂ) := fun μ ↦
      { toFun := fun X ↦ Matrix.trace (Lsupp a μ * X)
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
    have hWconv := tendsto_regauged_fixedBasis_matrix_entrywise
      (fun n ↦ Kraus.mixedMapLM (actTensor (O a) (B n)) (B n))
      (Kraus.mixedMapLM (actTensor (O a) b) b)
      (fun X i j ↦ by
        simp only [Kraus.mixedMapLM_apply, Matrix.sum_apply]
        exact tendsto_finsetSum _ fun p _ ↦
          tendsto_entry' (tendsto_mul' (tendsto_mul' (tendsto_pi_nhds.mp hBact_tend p)
            tendsto_const_nhds) (tendsto_adj' (tendsto_pi_nhds.mp hB p))) i j)
      (hMb_mult a) (w₀ a) (hw₀_fix a) φa
      (fun μ ↦ LinearMap.ext fun X ↦ by
        change Matrix.trace (Lsupp a μ * Kraus.mixedMapLM _ _ X) = Matrix.trace (Lsupp a μ * X)
        rw [trace_mul_mixedMapLM, hLsupp_fix a μ])
      (hw₀_pair a) (fun n ↦ WA n a) (fun n ↦ (li_of_tr_pair (hBfix n a).2.2).2)
      (fun n ↦ (hBfix n a).1)
    let ψa : Fin (m a) → (Matrix (Fin k) (Fin (χ a * k)) ℂ →ₗ[ℂ] ℂ) := fun ν ↦
      { toFun := fun Y ↦ Matrix.trace (Y * w₀ a ν)
        map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
        map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl }
    have hLconv := tendsto_regauged_fixedBasis_matrix_entrywise
      (fun n ↦ mixedAdjMapLM (actTensor (O a) (B n)) (B n))
      (mixedAdjMapLM (actTensor (O a) b) b)
      (fun Y i j ↦ by
        simp only [mixedAdjMapLM_apply, Matrix.sum_apply]
        exact tendsto_finsetSum _ fun p _ ↦
          tendsto_entry' (tendsto_mul' (tendsto_mul' (tendsto_adj' (tendsto_pi_nhds.mp hB p))
            tendsto_const_nhds) (tendsto_pi_nhds.mp hBact_tend p)) i j)
      (by rw [mixedAdjMapLM_charpoly_eq, hMb_mult a]) (Lsupp a) (hLsupp_fix a) ψa
      (fun ν ↦ LinearMap.ext fun Y ↦ by
        change Matrix.trace (mixedAdjMapLM _ _ Y * w₀ a ν) = Matrix.trace (Y * w₀ a ν)
        rw [← trace_mul_mixedMapLM, hw₀_fix a ν])
      (fun ν μ ↦ by
        change Matrix.trace (Lsupp a μ * w₀ a ν) = if ν = μ then 1 else 0
        rw [hw₀_pair a μ ν]; simp [eq_comm])
      (fun n μ ↦ σ n * VA n a μ) (fun n ↦ (li_of_tr_pair (hBfix n a).2.2).1)
      (fun n ↦ (hBfix n a).2.1)
    let Dmat : ℕ → Matrix (Fin (m a)) (Fin (m a)) ℂ :=
      fun n ν μ ↦ Matrix.trace ((σ n * VA n a μ) * w₀ a ν)
    have hWpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Cmat a n)⁻¹ ν μ • WA n a ν) atTop (𝓝 (w₀ a μ)) :=
      fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hWconv.2 μ i j
    have hLpi : ∀ μ, Tendsto (fun n ↦ ∑ ν, (Dmat n)⁻¹ ν μ • (σ n * VA n a ν))
        atTop (𝓝 (Lsupp a μ)) :=
      fun μ ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hLconv.2 μ i j
    let Pmat : ℕ → Matrix (Fin (m a)) (Fin (m a)) ℂ := fun n ↦ (Dmat n)⁻¹ᵀ * (Cmat a n)⁻¹
    have hP_tend : Tendsto Pmat atTop (𝓝 (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) := by
      refine tendsto_pi_nhds.mpr fun α ↦ tendsto_pi_nhds.mpr fun β ↦ ?_
      have htr := tendsto_tr' (tendsto_mul' (hLpi α) (hWpi β))
      rw [hw₀_pair a α β] at htr
      refine htr.congr fun n ↦ ?_
      simp only [Pmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        (hBfix n a).2.2]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hPinv := (tendsto_inv_of_isUnit_lim hP_tend isUnit_one).2
    rw [show (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)⁻¹ = 1 by simp] at hPinv
    have hCD_tend : Tendsto (fun n ↦ Cmat a n * (Dmat n)ᵀ) atTop (𝓝 1) := by
      refine hPinv.congr' ?_
      filter_upwards [hWconv.1, hLconv.1] with n hCn hDn
      have hCn' : IsUnit (Cmat a n) := hCn
      have hDn' : IsUnit (Dmat n) := hDn
      have hPmul : Pmat n * (Cmat a n * (Dmat n)ᵀ) = 1 := by
        have hCmul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCn')
        have hDmul : (Dmat n)⁻¹ᵀ * (Dmat n)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp hDn'), Matrix.transpose_one]
        simp only [Pmat, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Cmat a n)⁻¹ (Cmat a n), hCmul, Matrix.one_mul, hDmul]
      have hPunit : IsUnit (Pmat n) := ⟨⟨Pmat n, Cmat a n * (Dmat n)ᵀ, hPmul,
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (m a)))).mp hPmul⟩, rfl⟩
      rw [← Matrix.mul_one (Pmat n)⁻¹, ← hPmul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPunit), Matrix.one_mul]
    refine ⟨hWconv.1, hWpi, fun μ ↦ ?_⟩
    have hcomb : Tendsto (fun n ↦ ∑ α : Fin (m a), (Cmat a n * (Dmat n)ᵀ) μ α •
          (∑ ν : Fin (m a), (Dmat n)⁻¹ ν α • (σ n * VA n a ν)))
        atTop (𝓝 (∑ α : Fin (m a), (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ) μ α • Lsupp a α)) :=
      tendsto_finsetSum _ fun α _ ↦ (tendsto_entry' hCD_tend μ α).smul (hLpi α)
    rw [show ∑ α : Fin (m a), (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ) μ α • Lsupp a α =
        Lsupp a μ by simp [Matrix.one_apply]] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hLconv.1] with n hDn
    have hDn' : IsUnit (Dmat n) := hDn
    have hDmul : (Dmat n)ᵀ * (Dmat n)⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hDn'), Matrix.transpose_one]
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun
      (show (Cmat a n * (Dmat n)ᵀ) * (Dmat n)⁻¹ᵀ = Cmat a n by
        rw [Matrix.mul_assoc, hDmul, Matrix.mul_one]) μ) ν
  have hev_all : ∀ᶠ n in atTop, ∀ a : Fin r, IsUnit (Cmat a n) :=
    Filter.eventually_all.mpr fun a ↦ (hconv_a a).1
  let G : ℕ → ∀ a : Fin r, GL (Fin (m a)) ℂ := fun n a ↦
    if h : IsUnit (Cmat a n) then h.unit else 1
  let Vhat : ℕ → ∀ a, Fin (m a) → Matrix (Fin k) (Fin (χ a * k)) ℂ :=
    fun n a i ↦ ∑ i', (G n a : Matrix _ _ ℂ) i i' • VA n a i'
  let What : ℕ → ∀ a, Fin (m a) → Matrix (Fin (χ a * k)) (Fin k) ℂ :=
    fun n a i ↦ ∑ i', (((G n a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) i' i • WA n a i'
  have hG_eq : ∀ᶠ n in atTop, ∀ a, ((G n a : GL _ ℂ) : Matrix _ _ ℂ) = Cmat a n ∧
      (((G n a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = (Cmat a n)⁻¹ := by
    filter_upwards [hev_all] with n hn a
    have h1 : ((G n a : GL _ ℂ) : Matrix _ _ ℂ) = Cmat a n := by
      simp only [G, dite_eq_left (hn a), IsUnit.unit_spec]
    refine ⟨h1, ?_⟩
    have hmul : Cmat a n * (((G n a)⁻¹ : GL _ ℂ) : Matrix _ _ ℂ) = 1 := by
      rw [← h1]; exact Units.mul_inv (G n a)
    rw [← Matrix.mul_one (Cmat a n)⁻¹, ← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hn a)), Matrix.one_mul]
  have hWhat_tend : ∀ a μ, Tendsto (fun n ↦ What n a μ) atTop (𝓝 (w₀ a μ)) := fun a μ ↦
    ((hconv_a a).2.1 μ).congr' (by filter_upwards [hG_eq] with n hn; simp only [What, (hn a).2])
  have hσVhat_tend : ∀ a μ, Tendsto (fun n ↦ σ n * Vhat n a μ) atTop (𝓝 (Lsupp a μ)) :=
    fun a μ ↦ ((hconv_a a).2.2 μ).congr' (by
      filter_upwards [hG_eq] with n hn; simp only [Vhat, (hn a).1, Matrix.mul_sum, Matrix.mul_smul])
  have hActHat := fun n ↦ regauge_singleBlock_isBiorthogonal (hActB n) (G n)
  have hlim_red : ∀ (a : Fin r) (μ ν : Fin (m a)) (u : List (Fin d)), u ≠ [] →
      VC a μ * Kraus.evalWord (actTensor (O a) C) u * (idKron (χ a) Kᴴ * w₀ a ν) =
        (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord C u * Kᴴ) := by
    intro a μ ν u hu
    have h1 : Lsupp a μ * Kraus.evalWord (actTensor (O a) b) u * w₀ a ν =
        (if μ = ν then (1 : ℂ) else 0) • (τ * Kraus.evalWord b u) := by
      have htl := tendsto_mul'
        (tendsto_mul' (hσVhat_tend a μ) (tendsto_word' (tendsto_act' (O a) hB) u))
        (hWhat_tend a ν)
      refine tendsto_nhds_unique (htl.congr fun n ↦ ?_)
        (tendsto_const_nhds.smul (tendsto_mul' hστ (tendsto_word' hB u)))
      have hred_n : Vhat n a μ * Kraus.evalWord (actTensor (O a) (B n)) u * What n a ν =
          (if μ = ν then (1 : ℂ) else 0) • Kraus.evalWord (B n) u := by
        rw [evalWord_sandwiched_of_isBiorthogonal (hActHat n a) μ ν hu]; split_ifs <;> simp
      rw [Matrix.mul_assoc (σ n), Matrix.mul_assoc (σ n), hred_n, Matrix.mul_smul]
    have hτC_inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hτC_pd.isUnit)
    have hLHS : τC⁻¹ * Kᴴ * (Lsupp a μ * Kraus.evalWord (actTensor (O a) b) u * w₀ a ν) =
        VC a μ * Kraus.evalWord (actTensor (O a) C) u * (idKron (χ a) Kᴴ * w₀ a ν) := by
      simp only [Lsupp, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Kᴴ K, hKK, Matrix.one_mul, ← Matrix.mul_assoc τC⁻¹ τC, hτC_inv,
        Matrix.one_mul, ← Matrix.mul_assoc (idKron (χ a) Kᴴ),
        evalWord_intertwine_left _ _ _ (hidK a) u]; simp only [Matrix.mul_assoc]
    have hRHS : τC⁻¹ * Kᴴ * ((if μ = ν then (1 : ℂ) else 0) • (τ * Kraus.evalWord b u)) =
        (if μ = ν then (1 : ℂ) else 0) • (Kraus.evalWord C u * Kᴴ) := by
      rw [Matrix.mul_smul]; congr 1
      rw [Matrix.mul_assoc τC⁻¹, ← Matrix.mul_assoc Kᴴ τ, hKτ, ← Matrix.mul_assoc τC⁻¹,
        ← Matrix.mul_assoc τC⁻¹ (Kᴴ * τ * K), hτC_inv, Matrix.one_mul]
      exact evalWord_intertwine_left _ _ _ hinter u
    rw [← hLHS, ← hRHS]; exact congrArg (fun M ↦ τC⁻¹ * Kᴴ * M) h1
  -- Entrywise convergence of the regauged `singleBlockActionLMatrix`.
  refine ⟨G, ?_⟩
  rw [← hLC_eq]
  refine tendsto_pi_nhds.mpr fun a₀ ↦ tendsto_pi_nhds.mpr fun b₀ ↦ ?_
  rcases hCnorm with ⟨L₀, hL₀pos, hL₀inj⟩
  have hCnorm' : Kraus.IsNormal C := ⟨L₀, hL₀pos, hL₀inj⟩
  obtain ⟨s₀, hs₀ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective hDpos.ne' hL₀inj
  let w : List (Fin d) := List.ofFn s₀
  have hw_ne_nil : w ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  obtain ⟨r₀, c₀, hrc₀⟩ : ∃ r₀ c₀, Kraus.evalWord C w r₀ c₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hs₀ne (Matrix.ext fun i j ↦ h0 i j)
  let eSeq : SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a₀ b₀ 0 0 ≃
      Fin (m a₀) × Fin (m b₀) :=
    ⟨fun p ↦ (p.2.1, p.2.2), fun p ↦ ⟨0, p.1, p.2⟩,
      fun ⟨z, i, j⟩ ↦ by obtain rfl : z = 0 := Fin.eq_zero z; rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let Sseq_hat : ℕ → Fin (m a₀) × Fin (m b₀) → Matrix (Fin (χ a₀ * χ b₀ * k)) (Fin k) ℂ :=
    fun n p ↦ sequentialActionSynthesis (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
      (fun c _ _ ↦ What n c) a₀ b₀ 0 ⟨⟨0, p.2⟩, ⟨0, p.1⟩⟩
  let Sfus_hat : ℕ → FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a₀ b₀ 0 0 →
      Matrix (Fin (χ a₀ * χ b₀ * k)) (Fin k) ℂ :=
    fun n q ↦ fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
      WF (fun c _ _ ↦ What n c) a₀ b₀ 0 ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩
  let SseqC := sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
    (fun c _ _ ↦ VC c) a₀ b₀ 0
  let FanalC := fusionThenActionAnalysis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
    VF (fun c _ _ ↦ VC c) a₀ b₀ 0
  let FsynthC := fusionThenActionSynthesis (D := fun _ : Fin 1 ↦ D) (M := fun c _ _ ↦ m c)
    WF (fun c _ _ ↦ WC c) a₀ b₀ 0
  let Oab := mulTensor (O a₀) (O b₀)
  let WabB := fun n ↦ Kraus.evalWord (actTensor Oab (B n)) w
  let Wabb := Kraus.evalWord (actTensor Oab b) w
  let WabC := Kraus.evalWord (actTensor Oab C) w
  let Lproj : Fin (m a₀) × Fin (m b₀) → Matrix (Fin D) (Fin (χ a₀ * χ b₀ * k)) ℂ :=
    fun p ↦ SseqC ⟨⟨0, p.2⟩, ⟨0, p.1⟩⟩ * idKron (χ a₀ * χ b₀) Kᴴ
  let Mmat : ℕ → Matrix (Fin (m a₀) × Fin (m b₀)) (Fin (m a₀) × Fin (m b₀)) ℂ := fun n p q ↦
    (Kraus.evalWord C w r₀ c₀)⁻¹ * (Lproj p * WabB n * Sseq_hat n q * K) r₀ c₀
  let Ymat : ℕ → Matrix (Fin (m a₀) × Fin (m b₀))
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a₀ b₀ 0 0) ℂ := fun n p q ↦
    (Kraus.evalWord C w r₀ c₀)⁻¹ * (Lproj p * WabB n * Sfus_hat n q * K) r₀ c₀
  have hsys : ∀ n p q, Ymat n p q = ∑ q' : Fin (m a₀) × Fin (m b₀), Mmat n p q' *
      regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))
        a₀ b₀ (eSeq.symm q') q := by
    intro n p q
    have hbi := sequentialAction_isBiorthogonal (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
      (fun c _ _ ↦ Vhat n c) (fun c _ _ ↦ What n c)
      (fun c _ ↦ singleBlockBiorthogonal (hActHat n c)) a₀ b₀ 0
    have hcr : ∀ q' : Fin (m a₀) × Fin (m b₀),
        sequentialActionAnalysis (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
            (fun c _ _ ↦ Vhat n c) a₀ b₀ 0 ⟨⟨0, q'.2⟩, ⟨0, q'.1⟩⟩ * Sfus_hat n q =
          regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))
            a₀ b₀ (eSeq.symm q') q • (1 : Matrix (Fin k) (Fin k) ℂ) := fun q' ↦ by
      rw [← singleBlockActionLMatrix_regauge WF (VA n) (WA n) (G n)]
      exact actionLMatrix_cross (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
        VF WF (fun c _ _ ↦ Vhat n c) (fun c _ _ ↦ What n c) hF
        (fun c _ ↦ singleBlockBiorthogonal (hActHat n c))
        (fun _ ↦ hBnorm n) (fun _ ↦ hkpos) a₀ b₀ 0 0 (eSeq.symm q') q
    have hmat_eq : WabB n * Sfus_hat n q = ∑ q' : Fin (m a₀) × Fin (m b₀),
        regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))
          a₀ b₀ (eSeq.symm q') q • (WabB n * Sseq_hat n q') := by
      conv_lhs => rw [show WabB n = _ from hbi.evalWord w hw_ne_nil]
      rw [Matrix.sum_mul, ← (sequentialActionPathEquiv (M := fun c _ _ ↦ m c) a₀ b₀ 0).sum_comp,
        Fintype.sum_sigma, Fin.sum_univ_one, ← eSeq.symm.sum_comp]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      have hinter_q' := evalWord_intertwine_left _ _ _
        (fun i ↦ (hbi.letter_mul_synthesis ⟨⟨0, q'.2⟩, ⟨0, q'.1⟩⟩ i).symm) w
      change Sseq_hat n q' * Kraus.evalWord (B n) w *
          sequentialActionAnalysis (D := fun _ : Fin 1 ↦ k) (M := fun c _ _ ↦ m c)
            (fun c _ _ ↦ Vhat n c) a₀ b₀ 0 ⟨⟨0, q'.2⟩, ⟨0, q'.1⟩⟩ * Sfus_hat n q = _
      rw [Matrix.mul_assoc (Sseq_hat n q' * _), hcr q', Matrix.mul_smul, Matrix.mul_one, hinter_q']
    have hmul := congrArg (fun M ↦ (Kraus.evalWord C w r₀ c₀)⁻¹ * (Lproj p * M * K) r₀ c₀) hmat_eq
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] at hmul
    simp only [Ymat, Mmat, Matrix.mul_assoc] at hmul ⊢
    rw [hmul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hid_ab_w : idKron (χ a₀ * χ b₀) Kᴴ * Wabb = WabC * idKron (χ a₀ * χ b₀) Kᴴ :=
    evalWord_intertwine_left _ _ _ (fun x ↦ by
      rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
      simp only [hinter]) w
  have hWab_tend : Tendsto WabB atTop (𝓝 Wabb) := tendsto_word' (tendsto_act' Oab hB) w
  have hM_tend : Tendsto Mmat atTop (𝓝 (1 : Matrix (Fin (m a₀) × Fin (m b₀)) _ ℂ)) := by
    refine tendsto_pi_nhds.mpr fun ⟨i₀, j₀⟩ ↦ tendsto_pi_nhds.mpr fun ⟨i, j⟩ ↦ ?_
    let Sseq₀ := mulTensorAssocMatrix (χ a₀) (χ b₀) k * (idKron (χ a₀) (w₀ b₀ j) * w₀ a₀ i)
    have hprod : Tendsto (fun n ↦ Lproj (i₀, j₀) * WabB n * Sseq_hat n (i, j) * K)
        atTop (𝓝 (Lproj (i₀, j₀) * Wabb * Sseq₀ * K)) :=
      tendsto_mul' (tendsto_mul' (tendsto_mul' tendsto_const_nhds hWab_tend)
        (tendsto_mul' tendsto_const_nhds
          (tendsto_mul' (tendsto_idKron' (hWhat_tend b₀ j)) (hWhat_tend a₀ i)))) tendsto_const_nhds
    have hlim : Lproj (i₀, j₀) * Wabb * Sseq₀ * K =
        (if i₀ = i ∧ j₀ = j then (1 : ℂ) else 0) • Kraus.evalWord C w := by
      have hassocK : mulTensorAssocInvMatrix (χ a₀) (χ b₀) D * idKron (χ a₀ * χ b₀) Kᴴ *
          mulTensorAssocMatrix (χ a₀) (χ b₀) k = idKron (χ a₀) (idKron (χ b₀) Kᴴ) := by
        rw [assocInv_mul_idKron, Matrix.mul_assoc, mulTensorAssocInvMatrix_mul_matrix,
          Matrix.mul_one]
      have hinner : idKron (χ a₀) (VC b₀ j₀) *
            Kraus.evalWord (actTensor (O a₀) (actTensor (O b₀) C)) w *
            idKron (χ a₀) (idKron (χ b₀) Kᴴ * w₀ b₀ j) =
          (if j₀ = j then (1 : ℂ) else 0) •
            (Kraus.evalWord (actTensor (O a₀) C) w * idKron (χ a₀) Kᴴ) := by
        rw [show w = List.ofFn s₀ from rfl, evalWord_actTensor, evalWord_actTensor,
          idKron_mul_submatrix_sum, submatrix_sum_mul_idKron, submatrix_sum_mul_idKron]
        have hterm : ∀ t : Fin L₀ → Fin d,
            VC b₀ j₀ * Kraus.evalWord (actTensor (O b₀) C) (List.ofFn t) *
                (idKron (χ b₀) Kᴴ * w₀ b₀ j) =
              (if j₀ = j then (1 : ℂ) else 0) • (Kraus.evalWord C (List.ofFn t) * Kᴴ) := fun t ↦
          hlim_red b₀ j₀ j (List.ofFn t) (by rw [Ne, List.ofFn_eq_nil_iff]; exact hL₀pos.ne')
        simp_rw [hterm, Matrix.kronecker_smul, ← Finset.smul_sum]; rfl
      calc Lproj (i₀, j₀) * Wabb * Sseq₀ * K
          = VC a₀ i₀ * idKron (χ a₀) (VC b₀ j₀) *
              (mulTensorAssocInvMatrix (χ a₀) (χ b₀) D * WabC) *
              idKron (χ a₀ * χ b₀) Kᴴ * mulTensorAssocMatrix (χ a₀) (χ b₀) k *
              idKron (χ a₀) (w₀ b₀ j) * w₀ a₀ i * K := by
            simp only [Lproj, SseqC, Sseq₀, sequentialActionAnalysis, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) Kᴴ), hid_ab_w]
            simp only [Matrix.mul_assoc]
        _ = VC a₀ i₀ * (idKron (χ a₀) (VC b₀ j₀) *
              Kraus.evalWord (actTensor (O a₀) (actTensor (O b₀) C)) w *
              idKron (χ a₀) (idKron (χ b₀) Kᴴ * w₀ b₀ j)) * w₀ a₀ i * K := by
            rw [assocInvMatrix_mul_evalWord_actTensor_mulTensor']; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (mulTensorAssocInvMatrix (χ a₀) (χ b₀) D)
                (idKron (χ a₀ * χ b₀) Kᴴ),
              ← Matrix.mul_assoc (mulTensorAssocInvMatrix (χ a₀) (χ b₀) D *
                idKron (χ a₀ * χ b₀) Kᴴ), hassocK, ← idKron_mul]; simp only [Matrix.mul_assoc]
        _ = (if j₀ = j then (1 : ℂ) else 0) •
              ((VC a₀ i₀ * Kraus.evalWord (actTensor (O a₀) C) w *
                (idKron (χ a₀) Kᴴ * w₀ a₀ i)) * K) := by
            rw [hinner, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = (if i₀ = i ∧ j₀ = j then (1 : ℂ) else 0) • Kraus.evalWord C w := by
            rw [hlim_red a₀ i₀ i w hw_ne_nil, Matrix.smul_mul, Matrix.mul_assoc, hKK,
              Matrix.mul_one, smul_smul]
            by_cases h1 : i₀ = i <;> by_cases h2 : j₀ = j <;> simp [h1, h2]
    have hscal := (tendsto_const_nhds (x := (Kraus.evalWord C w r₀ c₀)⁻¹)).mul
      (tendsto_entry' hprod r₀ c₀)
    rw [hlim] at hscal
    simpa only [Mmat, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (Kraus.evalWord C w r₀ c₀)⁻¹, mul_assoc, mul_inv_cancel₀ hrc₀, mul_one,
      Matrix.one_apply, Prod.mk.injEq] using hscal
  let Llim : Matrix (Fin (m a₀) × Fin (m b₀))
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a₀ b₀ 0 0) ℂ :=
    fun p q ↦ singleBlockActionLMatrix WF VC WC a₀ b₀ (eSeq.symm p) q
  have hY_tend : Tendsto Ymat atTop (𝓝 Llim) := by
    refine tendsto_pi_nhds.mpr fun ⟨i₀, j₀⟩ ↦ tendsto_pi_nhds.mpr fun ⟨c, k', μ⟩ ↦ ?_
    let Sfus₀ := kronId (WF a₀ b₀ c μ) k * w₀ c k'
    have hprod : Tendsto (fun n ↦ Lproj (i₀, j₀) * WabB n * Sfus_hat n ⟨c, k', μ⟩ * K)
        atTop (𝓝 (Lproj (i₀, j₀) * Wabb * Sfus₀ * K)) :=
      tendsto_mul' (tendsto_mul' (tendsto_mul' tendsto_const_nhds hWab_tend)
        (tendsto_mul' tendsto_const_nhds (hWhat_tend c k'))) tendsto_const_nhds
    have hlim : Lproj (i₀, j₀) * Wabb * Sfus₀ * K =
        singleBlockActionLMatrix WF VC WC a₀ b₀ ⟨0, i₀, j₀⟩ ⟨c, k', μ⟩ • Kraus.evalWord C w := by
      have hbiC := fusionThenAction_isBiorthogonal (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
        VF WF (fun a _ _ ↦ VC a) (fun a _ _ ↦ WC a) hF
        (fun x _ ↦ singleBlockBiorthogonal (hActC x)) a₀ b₀ 0
      have hSseqC_w : SseqC ⟨⟨0, j₀⟩, ⟨0, i₀⟩⟩ * WabC =
          ∑ q : FusionActionMultiplicity Nf (fun a _ _ ↦ m a) a₀ b₀ 0 0,
            singleBlockActionLMatrix WF VC WC a₀ b₀ ⟨0, i₀, j₀⟩ q •
              (FanalC ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩ * WabC) := by
        conv_lhs => rw [show WabC = _ from hbiC.evalWord w hw_ne_nil]
        rw [Matrix.mul_sum,
          ← (fusionActionPathEquiv (N := Nf) (M := fun a _ _ ↦ m a) a₀ b₀ 0).sum_comp,
          Fintype.sum_sigma, Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hcr : SseqC ⟨⟨0, j₀⟩, ⟨0, i₀⟩⟩ * FsynthC ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩ =
            singleBlockActionLMatrix WF VC WC a₀ b₀ ⟨0, i₀, j₀⟩ q • (1 : Matrix (Fin D) _ ℂ) :=
          actionLMatrix_cross (D := fun _ : Fin 1 ↦ D) (M := fun a _ _ ↦ m a)
            VF WF (fun a _ _ ↦ VC a) (fun a _ _ ↦ WC a) hF
            (fun x _ ↦ singleBlockBiorthogonal (hActC x)) (fun _ ↦ hCnorm') (fun _ ↦ hDpos)
            a₀ b₀ 0 0 ⟨0, i₀, j₀⟩ q
        have hinter_q := evalWord_intertwine_left _ _ _
          (hbiC.analysis_mul_letter ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩) w
        change SseqC ⟨⟨0, j₀⟩, ⟨0, i₀⟩⟩ * (FsynthC ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩ *
            Kraus.evalWord C w * FanalC ⟨⟨q.1, q.2.2⟩, ⟨0, q.2.1⟩⟩) = _
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcr, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_mul]
        exact congrArg (_ • ·) hinter_q.symm
      have hzip_ne : ∀ t : Fin L₀ → Fin d, List.zip (List.ofFn s₀) (List.ofFn t) ≠ [] :=
        fun t h0 ↦ by
          have := congrArg List.length h0
          simp only [List.length_zip, List.length_ofFn, min_self, List.length_nil] at this; omega
      have hfus_diag : kronId (VF a₀ b₀ c μ) D * WabC * kronId (WF a₀ b₀ c μ) D =
          Kraus.evalWord (actTensor (O c) C) w := by
        rw [show WabC = Kraus.evalWord (actTensor Oab C) (List.ofFn s₀) from rfl,
          show w = List.ofFn s₀ from rfl, evalWord_actTensor, evalWord_actTensor,
          kronId_mul_submatrix_sum, submatrix_sum_mul_kronId]
        refine congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix _ _) (Finset.sum_congr rfl fun t _ ↦ ?_)
        have hF_t := evalWord_sandwiched_of_isBiorthogonal (hF a₀ b₀) ⟨c, μ⟩ ⟨c, μ⟩ (hzip_ne t)
        simp only [↓reduceDIte] at hF_t
        rw [mpoEvalWord_eq_krausEvalWord_zip _ _ _ (by simp),
          mpoEvalWord_eq_krausEvalWord_zip _ _ _ (by simp), hF_t]
      have hfus_off : ∀ (c₁ : Fin r) (μ₁ : Fin (Nf a₀ b₀ c₁)),
          (⟨c₁, μ₁⟩ : (c' : Fin r) × Fin (Nf a₀ b₀ c')) ≠ ⟨c, μ⟩ →
          kronId (VF a₀ b₀ c₁ μ₁) D * WabC * kronId (WF a₀ b₀ c μ) D = 0 := fun c₁ μ₁ hne ↦ by
        rw [show WabC = Kraus.evalWord (actTensor Oab C) (List.ofFn s₀) from rfl,
          evalWord_actTensor, kronId_mul_submatrix_sum, submatrix_sum_mul_kronId]
        have hzero : ∀ t : Fin L₀ → Fin d,
            (VF a₀ b₀ c₁ μ₁ * MPOTensor.evalWord Oab (List.ofFn s₀) (List.ofFn t) * WF a₀ b₀ c μ) ⊗ₖ
              Kraus.evalWord C (List.ofFn t) = 0 := fun t ↦ by
          have hF_t := evalWord_sandwiched_of_isBiorthogonal (hF a₀ b₀) ⟨c₁, μ₁⟩ ⟨c, μ⟩ (hzip_ne t)
          simp only [hne, ↓reduceDIte] at hF_t
          rw [mpoEvalWord_eq_krausEvalWord_zip _ _ _ (by simp), hF_t, Matrix.zero_kronecker]
        simp [hzero]
      calc Lproj (i₀, j₀) * Wabb * Sfus₀ * K
          = (SseqC ⟨⟨0, j₀⟩, ⟨0, i₀⟩⟩ * WabC) * kronId (WF a₀ b₀ c μ) D *
              (idKron (χ c) Kᴴ * w₀ c k') * K := by
            simp only [Lproj, Sfus₀, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) Kᴴ), hid_ab_w, Matrix.mul_assoc,
              ← Matrix.mul_assoc (idKron (χ a₀ * χ b₀) Kᴴ), ← kronId_mul_idKron (WF a₀ b₀ c μ) Kᴴ]
            simp only [Matrix.mul_assoc]
        _ = ∑ q : FusionActionMultiplicity Nf (fun a _ _ ↦ m a) a₀ b₀ 0 0,
              singleBlockActionLMatrix WF VC WC a₀ b₀ ⟨0, i₀, j₀⟩ q •
                (VC q.1 q.2.1 * (kronId (VF a₀ b₀ q.1 q.2.2) D * WabC * kronId (WF a₀ b₀ c μ) D) *
                  (idKron (χ c) Kᴴ * w₀ c k') * K) := by
            rw [hSseqC_w]
            simp only [FanalC, fusionThenActionAnalysis, Matrix.sum_mul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = singleBlockActionLMatrix WF VC WC a₀ b₀ ⟨0, i₀, j₀⟩ ⟨c, k', μ⟩ •
              Kraus.evalWord C w := by
            rw [Finset.sum_eq_single ⟨c, k', μ⟩]
            · dsimp only; rw [hfus_diag, hlim_red c k' k' w hw_ne_nil]
              simp only [↓reduceIte, one_smul, Matrix.mul_assoc, hKK, Matrix.mul_one]
            · intro q _ hqne
              by_cases hcμ : (⟨q.1, q.2.2⟩ : (c' : Fin r) × Fin (Nf a₀ b₀ c')) = ⟨c, μ⟩
              · obtain ⟨c₁, k₁, μ₁⟩ := q; simp only [Sigma.mk.inj_iff] at hcμ
                obtain ⟨rfl, hμ⟩ := hcμ; obtain rfl := eq_of_heq hμ
                have hk₁ : k₁ ≠ k' := fun hk ↦ hqne (by subst hk; rfl)
                dsimp only; rw [hfus_diag, hlim_red c₁ k₁ k' w hw_ne_nil]; simp [hk₁]
              · rw [hfus_off q.1 q.2.2 hcμ, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul,
                  smul_zero]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hscal := (tendsto_const_nhds (x := (Kraus.evalWord C w r₀ c₀)⁻¹)).mul
      (tendsto_entry' hprod r₀ c₀)
    rw [hlim] at hscal
    simpa only [Ymat, Llim, eSeq, Equiv.coe_fn_symm_mk, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (Kraus.evalWord C w r₀ c₀)⁻¹, mul_assoc, mul_inv_cancel₀ hrc₀, mul_one] using hscal
  obtain ⟨hev_Munit, hMinv_tend⟩ := tendsto_inv_of_isUnit_lim hM_tend isUnit_one
  rw [show (1 : Matrix (Fin (m a₀) × Fin (m b₀)) _ ℂ)⁻¹ = 1 by simp] at hMinv_tend
  have hprod_tend : Tendsto (fun n ↦ (Mmat n)⁻¹ * Ymat n) atTop (𝓝 Llim) := by
    have h := tendsto_mul' hMinv_tend hY_tend; rwa [Matrix.one_mul] at h
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  have hent := tendsto_entry' hprod_tend (eSeq p) q
  have hp : eSeq.symm (eSeq p) = p := eSeq.symm_apply_apply p
  change Tendsto (fun k ↦ ((Mmat k)⁻¹ * Ymat k) (eSeq p) q) atTop
    (𝓝 (singleBlockActionLMatrix WF VC WC a₀ b₀ (eSeq.symm (eSeq p)) q)) at hent
  rw [hp] at hent
  refine hent.congr' ?_
  filter_upwards [hev_Munit] with n hMn
  have hMmul := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMn)
  simp only [Matrix.mul_apply, hsys n]
  rw [show ∑ r', (Mmat n)⁻¹ (eSeq p) r' * ∑ q', Mmat n r' q' *
        regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))
          a₀ b₀ (eSeq.symm q') q =
      ∑ q', (∑ r', (Mmat n)⁻¹ (eSeq p) r' * Mmat n r' q') *
        regaugeSingleBlockLSymbols (G n) (singleBlockActionLMatrix WF (VA n) (WA n))
          a₀ b₀ (eSeq.symm q') q by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm]
  rw [Finset.sum_eq_single (eSeq p)]
  · have h := congrFun (congrFun hMmul (eSeq p)) (eSeq p)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h; rw [h, one_mul, hp]
  · intro q' _ hq'
    have h := congrFun (congrFun hMmul (eSeq p)) q'
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hq')] at h; rw [h, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end FusionSequenceStability

end MPSTensor.MPOSymmetry
