/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.InjectivePhaseCapstone

/-!
# General fusion-category pointwise exact-MPS phase classification and embeddings

Packages varying-bond, non-differentiable, non-continuous-tensor pointwise-normal exact-MPS
phase invariance (`FusionPointwisePhaseInvariance`) together with fusion-compatible isometric
endpoint embeddings (`FusionEndpointEmbedding`) and the arbitrary-alphabet three-stage canonical
parent path (`arbitraryPhysicalMixedCanonicalParentPath`) for general finite fusion-category MPO
symmetries with arbitrary fusion multiplicities `Nf a b c : ℕ` and arbitrary single-block action
multiplicities `m a : ℕ`:

1. **General fusion endpoint embeddings:** `FusionEndpointEmbedding` formalizes isometric physical
   embeddings `(A₀, O₀, WF₀) ↪ (O, WF)` compatible with exact action restriction and fusion
   synthesis restriction. `FusionEndpointEmbedding.exists_exact_action_lMatrix_eq` transports exact
   biorthogonal action decompositions and preserves `singleBlockActionLMatrix` verbatim (with no
   injectivity needed). `fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left` and
   `fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right` construct the left and right
   embeddings into `arbitraryPhysicalMixedMPO`.
2. **Constructive pointwise-normal fusion ground path:**
   `arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise` upgrades the three-stage canonical
   parent path of `arbitraryPhysicalMixedCanonicalParentPath` (for arbitrary `Nf` and arbitrary `m`
   under union adjoint closure) to a `FusionPointwiseNormalMPSGroundPath` of bond bound
   `D₀ + D₁`.
3. **Unified pointwise exact-MPS phase equivalence:** `IsSameFusionMPOPointwiseExactMPSPhase`
   defines phase equivalence between two general fusion-symmetric endpoints via common ambient
   fusing MPOs, `FusionEndpointEmbedding`s, and a `FusionPointwiseNormalMPSGroundPath` between the
   embedded canonical two-site parents.
   - **Unconditional necessity:** `IsSameFusionMPOPointwiseExactMPSPhase.actionMultiplicity_eq`
     proves automatic equality of action multiplicities `m₀ = m₁`, and
     `IsSameFusionMPOPointwiseExactMPSPhase.exists_continuous_orbit_path` produces a continuous path
     in the quotient orbit space `SingleBlockLSymbolOrbit Nf m` connecting the endpoint gauge
     classes.
   - **Local-rigidity necessity:**
     `FusionPointwiseNormalMPSGroundPath.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid`
     upgrades embedded varying-bond paths in any `LocallyRigidSingleBlockLSymbols` set to exact
     `ActionLMatrixGaugeEquiv`.
   - **Sufficiency:** `isSameFusionMPOPointwiseExactMPSPhase_of_union_adjoint` (arbitrary `Nf`,
     arbitrary `m`, equal raw `actionLMatrix` + union adjoint closure) and
     `isSameFusionMPOPointwiseExactMPSPhase_of_scalarGram` (arbitrary `Nf`, multiplicity one,
     scalar physical Gram, periodic-adjoint normal MPOs, `ActionLMatrixGaugeEquiv`) construct
     `IsSameFusionMPOPointwiseExactMPSPhase`.

**Scope restriction (interior exact MPS ground lines, local Ocneanu rigidity, and scalar physical
Gram):** Necessity assumes pointwise bounded-bond normal MPS ground lines with exact single-block
action decompositions along `[0, 1]`; exact endpoint `ActionLMatrixGaugeEquiv` additionally assumes
local orbit openness (`LocallyRigidSingleBlockLSymbols`). Sufficiency without an explicit union
adjoint-closure hypothesis assumes multiplicity one, scalar physical Gram, and periodic-adjoint
normal endpoint MPOs with injective polar compressions. General fusion-category Ocneanu rigidity,
non-scalar physical Gram, and beyond-MPS gapped paths remain open; see
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1551–1692); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPSTensor MPTensor
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)
open TNLean.MPS.MPOPointwiseGroundPathClass (IsUniqueGroundLine)
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

/-! ### Fusion-compatible isometric embeddings for general fusion symmetries -/

/-- A fusion-compatible isometric physical embedding `E : Matrix (Fin d) (Fin d₀) ℂ` of a
general fusion-category MPO-symmetric endpoint `(A₀, O₀, WF₀)` into a common ambient
fusing MPO representation `(O, WF)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1255–1264 and 1582–1689). -/
structure FusionEndpointEmbedding {r d₀ D₀ d : ℕ} {χ₀ χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (A₀ : MPSTensor d₀ D₀)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (E : Matrix (Fin d) (Fin d₀) ℂ) where
  isometry : Eᴴ * E = 1
  proj : ∀ a : Fin r, Matrix (Fin (χ₀ a)) (Fin (χ a)) ℂ
  incl : ∀ a : Fin r, Matrix (Fin (χ a)) (Fin (χ₀ a)) ℂ
  retract : ∀ a : Fin r, proj a * incl a = 1
  act_restrict : ∀ (a : Fin r) (i : Fin d),
    actTensor (O a) (rotatePhysical E A₀) i =
      kronId (incl a) D₀ * rotatePhysical E (actTensor (O₀ a) A₀) i * kronId (proj a) D₀
  fusion_restrict : ∀ a b c μ,
    stackedBondMap (proj a) (proj b) * WF a b c μ * incl c = WF₀ a b c μ

/-- Identity `FusionEndpointEmbedding` on a common physical space. -/
def FusionEndpointEmbedding.refl {r d D : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (A : MPSTensor d D)
    (O : ∀ a : Fin r, MPOTensor d (χ a))
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ) :
    FusionEndpointEmbedding A O WF O WF 1 where
  isometry := by simp
  proj _ := 1
  incl _ := 1
  retract _ := by simp
  act_restrict _ _ := by
    rw [rotatePhysical_one, rotatePhysical_one, kronId_one, Matrix.one_mul, Matrix.mul_one]
  fusion_restrict a b c μ := by
    have h1 : stackedBondMap (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ)
        (1 : Matrix (Fin (χ b)) (Fin (χ b)) ℂ) = 1 := by
      ext x y; obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;>
        simp [stackedBondMap, Matrix.one_apply, h1, h2]
    rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- **Transport of exact action decompositions and `singleBlockActionLMatrix` along a
`FusionEndpointEmbedding`:** any exact biorthogonal action decomposition of `O₀` on `A₀` induces
one of `O` on `rotatePhysical E A₀` with the exact same `singleBlockActionLMatrix` verbatim.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase` and lines 1632–1685). -/
theorem FusionEndpointEmbedding.exists_exact_action_lMatrix_eq
    {r d₀ D₀ d : ℕ} {χ₀ χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {A₀ : MPSTensor d₀ D₀} {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (emb : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E)
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a)) :
    ∃ (VA' : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ)
      (WA' : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) (rotatePhysical E A₀))
        (fun _ : Fin (m a) ↦ rotatePhysical E A₀) (VA' a) (WA' a)) ∧
      singleBlockActionLMatrix WF VA' WA' = singleBlockActionLMatrix WF₀ VA₀ WA₀ := by
  let VA' : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ :=
    fun a μ ↦ VA₀ a μ * kronId (emb.proj a) D₀
  let WA' : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ :=
    fun a μ ↦ kronId (emb.incl a) D₀ * WA₀ a μ
  have hPI : ∀ a, kronId (emb.proj a) D₀ * kronId (emb.incl a) D₀ = 1 := fun a ↦ by
    rw [kronId_mul, emb.retract a, kronId_one]
  refine ⟨VA', WA', fun a ↦ ⟨fun μ ↦ ?_, fun μ ν hne ↦ ?_, fun p ↦ ?_⟩, ?_⟩
  · simp only [VA', WA', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (emb.proj a) D₀), hPI a, Matrix.one_mul,
      (hAct₀ a).retract μ]
  · simp only [VA', WA', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kronId (emb.proj a) D₀), hPI a, Matrix.one_mul,
      (hAct₀ a).orthogonal μ ν hne]
  · rw [emb.act_restrict a p]
    simp only [rotatePhysical_apply, (hAct₀ a).letter, Finset.smul_sum, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, VA', WA', Matrix.mul_assoc]
    rw [Finset.sum_comm]
  · funext a b ⟨_, i, j⟩ ⟨c, k, μ⟩
    change (D₀ : ℂ)⁻¹ * Matrix.trace
        (VA' a i * idKron (χ a) (VA' b j) * mulTensorAssocInvMatrix (χ a) (χ b) D₀ *
          (kronId (WF a b c μ) D₀ * WA' c k)) =
      (D₀ : ℂ)⁻¹ * Matrix.trace
        (VA₀ a i * idKron (χ₀ a) (VA₀ b j) *
          mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) D₀ *
          (kronId (WF₀ a b c μ) D₀ * WA₀ c k))
    have hstack : idKron (χ₀ a) (emb.proj b) * kronId (emb.proj a) (χ b) =
        stackedBondMap (emb.proj a) (emb.proj b) := by
      ext x y; obtain ⟨⟨x₁, x₂⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨y₁, y₂⟩, rfl⟩ := finProdFinEquiv.surjective y
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp [stackedBondMap, kronId, idKron, Matrix.one_apply, mul_comm]
    have hassoc : mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) D₀ *
          kronId (stackedBondMap (emb.proj a) (emb.proj b)) D₀ =
        idKron (χ₀ a) (kronId (emb.proj b) D₀) * kronId (emb.proj a) (χ b * D₀) *
          mulTensorAssocInvMatrix (χ a) (χ b) D₀ := by
      rw [← hstack, ← kronId_mul, ← Matrix.mul_assoc, assocInv_mul_kronId_idKron,
        Matrix.mul_assoc, assocInv_mul_kronId_kronId, Matrix.mul_assoc]
    have hseq : VA' a i * idKron (χ a) (VA' b j) * mulTensorAssocInvMatrix (χ a) (χ b) D₀ =
        VA₀ a i * idKron (χ₀ a) (VA₀ b j) *
          mulTensorAssocInvMatrix (χ₀ a) (χ₀ b) D₀ *
          kronId (stackedBondMap (emb.proj a) (emb.proj b)) D₀ := by
      calc VA' a i * idKron (χ a) (VA' b j) * mulTensorAssocInvMatrix (χ a) (χ b) D₀
          = VA₀ a i * (kronId (emb.proj a) D₀ * idKron (χ a) (VA₀ b j)) *
              idKron (χ a) (kronId (emb.proj b) D₀) *
              mulTensorAssocInvMatrix (χ a) (χ b) D₀ := by
            simp only [VA', ← idKron_mul, Matrix.mul_assoc]
        _ = VA₀ a i * idKron (χ₀ a) (VA₀ b j) *
              (kronId (emb.proj a) (χ₀ b * D₀) * idKron (χ a) (kronId (emb.proj b) D₀)) *
              mulTensorAssocInvMatrix (χ a) (χ b) D₀ := by
            rw [kronId_mul_idKron]; simp only [Matrix.mul_assoc]
        _ = VA₀ a i * idKron (χ₀ a) (VA₀ b j) *
              (idKron (χ₀ a) (kronId (emb.proj b) D₀) * kronId (emb.proj a) (χ b * D₀) *
                mulTensorAssocInvMatrix (χ a) (χ b) D₀) := by
            rw [kronId_mul_idKron]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hassoc]; simp only [Matrix.mul_assoc]
    rw [hseq]
    have hW : kronId (stackedBondMap (emb.proj a) (emb.proj b)) D₀ *
          (kronId (WF a b c μ) D₀ * WA' c k) =
        kronId (WF₀ a b c μ) D₀ * WA₀ c k := by
      simp only [WA', ← Matrix.mul_assoc, kronId_mul, emb.fusion_restrict a b c μ]
    rw [Matrix.mul_assoc _ (kronId (stackedBondMap _ _) D₀), hW]

/-! ### Left and right fusion embeddings into `arbitraryPhysicalMixedMPO` -/

private lemma castAdd_ne_natAdd' {m n : ℕ} (a : Fin m) (b : Fin n) :
    Fin.castAdd n a ≠ Fin.natAdd m b := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma rotatePhysical_sum_sandwich' {d₁ d₂ D₁ D₂ m : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℂ)
    (A : MPSTensor d₂ D₁) (W : Fin m → Matrix (Fin D₂) (Fin D₁) ℂ)
    (V : Fin m → Matrix (Fin D₁) (Fin D₂) ℂ) (i : Fin d₁) :
    rotatePhysical M (fun j ↦ ∑ μ, W μ * A j * V μ) i =
      ∑ μ, W μ * rotatePhysical M A i * V μ := by
  rw [rotatePhysical_apply]; simp only [Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    simp [rotatePhysical_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma kronId_coordIncl_mul' {χ₀ χ D n : ℕ} (e : Fin χ₀ ↪ Fin χ)
    (M : Matrix (Fin (χ₀ * D)) (Fin n) ℂ) (α : Fin χ) (i : Fin D) (k : Fin n) :
    (kronId (Matrix.coordinateInclusion e) D * M) (finProdFinEquiv (α, i)) k =
      ∑ α', if α = e α' then M (finProdFinEquiv (α', i)) k else 0 := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [kronId, Matrix.coordinateInclusion, Matrix.one_apply]

private lemma mul_kronId_coordIncl_adj' {χ₀ χ D n : ℕ} (e : Fin χ₀ ↪ Fin χ)
    (M : Matrix (Fin n) (Fin (χ₀ * D)) ℂ) (k : Fin n) (β : Fin χ) (j : Fin D) :
    (M * kronId (Matrix.coordinateInclusion e)ᴴ D) k (finProdFinEquiv (β, j)) =
      ∑ β', if β = e β' then M k (finProdFinEquiv (β', j)) else 0 := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [kronId, Matrix.coordinateInclusion, Matrix.one_apply]

private lemma mul3_apply' {l m n p : Type*} [Fintype m] [Fintype n] (A : Matrix l m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n p ℂ) (x : l) (y : p) :
    (A * B * C) x y = ∑ j, (∑ k, A x k * B k j) * C j y := by simp only [Matrix.mul_apply]

private theorem changeBasis_act_restrict' {d d₀ d' D χ₀ χ m : ℕ}
    {J : Matrix (Fin d') (Fin d) ℂ} (hJ : Jᴴ * J = 1) {E : Matrix (Fin d') (Fin d₀) ℂ}
    {I : Matrix (Fin χ) (Fin χ₀) ℂ} {M : MPOTensor d χ} {O₀ : MPOTensor d₀ χ₀}
    {A₀ : MPSTensor d₀ D} {B₀ : MPSTensor d D}
    {V₀ : Fin m → Matrix (Fin D) (Fin (χ₀ * D)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D)) (Fin D) ℂ}
    (hEB : rotatePhysical J B₀ = rotatePhysical E A₀)
    (hM : ∀ p,
      actTensor M B₀ p = ∑ μ, (kronId I D * W₀ μ) * B₀ p * (V₀ μ * kronId Iᴴ D))
    (hA₀ : ∀ p, actTensor O₀ A₀ p = ∑ μ, W₀ μ * A₀ p * V₀ μ) (i : Fin d') :
    actTensor (changePhysicalBasis J M) (rotatePhysical E A₀) i =
      kronId I D * rotatePhysical E (actTensor O₀ A₀) i * kronId Iᴴ D := by
  rw [actTensor_changePhysicalBasis, ← hEB, rotatePhysical_rotatePhysical, hJ,
    rotatePhysical_one, funext hM, rotatePhysical_sum_sandwich', hEB, funext hA₀,
    rotatePhysical_sum_sandwich', Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun μ _ ↦ by simp only [Matrix.mul_assoc]

private theorem mixedEndpointMPO_act_left' {D₀ D₁ χ₀ χ₁ m : ℕ}
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {B₀ : MPSTensor (D₀ * D₀) D₀}
    (h₀ : IsBiorthogonalDecomposition (actTensor T₀ B₀) (fun _ : Fin m ↦ B₀) V₀ W₀)
    (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    actTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (mixedEndpointLeftTensor B₀ D₁) p =
      ∑ μ, (kronId (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀) χ₁)) D₀ *
          W₀ μ) * mixedEndpointLeftTensor B₀ D₁ p *
        (V₀ μ * kronId
          (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀) χ₁))ᴴ D₀) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective p; ext a b
  obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  have hL : ∀ k l,
      mixedEndpointLeftTensor B₀ D₁ (mixedEndpointPhysicalEquiv D₀ D₁ (k, l)) =
        match k, l with | .inl k, .inl l => B₀ (finProdFinEquiv (k, l)) | _, _ => 0 :=
    fun k l ↦ by
      cases k <;> cases l <;> simp [mixedEndpointLeftTensor, mixedEndpointPhysicalEquiv]
  rw [actTensor_apply_finProdFinEquiv, ← (mixedEndpointPhysicalEquiv D₀ D₁).sum_comp,
    Fintype.sum_prod_type]
  simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply, hL,
    Matrix.sum_apply, mul3_apply', kronId_coordIncl_mul', mul_kronId_coordIncl_adj',
    Fin.castAddEmb_apply, Fintype.sum_sum_type, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rcases r with r | r <;> rcases s with s | s <;> rcases α with α | α <;> rcases β with β | β
  · simp only [mixedEndpointMPOLetter, finSumFinEquiv_apply_left, Fin.castAdd_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hlet := congrFun (congrFun (h₀.letter (finProdFinEquiv (r, s)))
      (finProdFinEquiv (α, i))) (finProdFinEquiv (β, j))
    rw [actTensor_apply_finProdFinEquiv, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type] at hlet
    simpa only [Matrix.sum_apply, Matrix.mul_apply] using hlet
  all_goals simp only [mixedEndpointMPOLetter, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    (castAdd_ne_natAdd' _ _).symm, ↓reduceIte]

private theorem mixedEndpointMPO_act_right' {D₀ D₁ χ₀ χ₁ m : ℕ}
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    {B₁ : MPSTensor (D₁ * D₁) D₁}
    (h₁ : IsBiorthogonalDecomposition (actTensor T₁ B₁) (fun _ : Fin m ↦ B₁) V₁ W₁)
    (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    actTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (mixedEndpointRightTensor B₁ D₀) p =
      ∑ μ, (kronId (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁) χ₀)) D₁ *
          W₁ μ) * mixedEndpointRightTensor B₁ D₀ p *
        (V₁ μ * kronId
          (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁) χ₀))ᴴ D₁) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective p; ext a b
  obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  have hR : ∀ k l,
      mixedEndpointRightTensor B₁ D₀ (mixedEndpointPhysicalEquiv D₀ D₁ (k, l)) =
        match k, l with | .inr k, .inr l => B₁ (finProdFinEquiv (k, l)) | _, _ => 0 :=
    fun k l ↦ by
      cases k <;> cases l <;>
        simp [mixedEndpointRightTensor_apply, mixedEndpointPhysicalEquiv]
  rw [actTensor_apply_finProdFinEquiv, ← (mixedEndpointPhysicalEquiv D₀ D₁).sum_comp,
    Fintype.sum_prod_type]
  simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR,
    Matrix.sum_apply, mul3_apply', kronId_coordIncl_mul', mul_kronId_coordIncl_adj',
    Fin.natAddEmb_apply, Fintype.sum_sum_type, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  rcases r with r | r <;> rcases s with s | s <;> rcases α with α | α <;> rcases β with β | β
  case inr.inr.inr.inr =>
    simp only [mixedEndpointMPOLetter, finSumFinEquiv_apply_right, Fin.natAdd_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hlet := congrFun (congrFun (h₁.letter (finProdFinEquiv (r, s)))
      (finProdFinEquiv (α, i))) (finProdFinEquiv (β, j))
    rw [actTensor_apply_finProdFinEquiv, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type] at hlet
    simpa only [Matrix.sum_apply, Matrix.mul_apply] using hlet
  all_goals simp only [mixedEndpointMPOLetter, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    castAdd_ne_natAdd', ↓reduceIte]

private theorem mixedFusionSynthesis_restrict_left {χ₀a χ₀b χ₀c χ₁a χ₁b χ₁c : ℕ}
    (W₀ : Matrix (Fin (χ₀a * χ₀b)) (Fin χ₀c) ℂ)
    (W₁ : Matrix (Fin (χ₁a * χ₁b)) (Fin χ₁c) ℂ) :
    stackedBondMap (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀a) χ₁a))ᴴ
        (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀b) χ₁b))ᴴ *
      mixedEndpointMPOFusionSynthesis W₀ W₁ *
      Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀c) χ₁c) = W₀ := by
  ext x r; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [mul3_apply']
  rw [Finset.sum_eq_single (Fin.castAdd χ₁c r)
    (fun _ _ hj ↦ by simp [Matrix.coordinateInclusion, hj]) (by simp)]
  simp only [Matrix.coordinateInclusion, Fin.castAddEmb_apply, ↓reduceIte, mul_one,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, stackedBondMap]
  rw [Finset.sum_eq_single (Fin.castAdd χ₁a a)
    (fun _ _ h ↦ by simp [Matrix.coordinateInclusion, h]) (by simp)]
  rw [Finset.sum_eq_single (Fin.castAdd χ₁b b)
    (fun _ _ h ↦ by simp [Matrix.coordinateInclusion, h]) (by simp)]
  simp [Matrix.coordinateInclusion, mixedEndpointMPOFusionSynthesis,
    mixedEndpointFusionSynthesis, mixedEndpointActedEquiv, ← finSumFinEquiv_apply_left]

private theorem mixedFusionSynthesis_restrict_right
    {χ₀a χ₀b χ₀c χ₁a χ₁b χ₁c : ℕ}
    (W₀ : Matrix (Fin (χ₀a * χ₀b)) (Fin χ₀c) ℂ)
    (W₁ : Matrix (Fin (χ₁a * χ₁b)) (Fin χ₁c) ℂ) :
    stackedBondMap (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁a) χ₀a))ᴴ
        (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁b) χ₀b))ᴴ *
      mixedEndpointMPOFusionSynthesis W₀ W₁ *
      Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁c) χ₀c) = W₁ := by
  ext x r; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [mul3_apply']
  rw [Finset.sum_eq_single (Fin.natAdd χ₀c r)
    (fun _ _ hj ↦ by simp [Matrix.coordinateInclusion, hj]) (by simp)]
  simp only [Matrix.coordinateInclusion, Fin.natAddEmb_apply, ↓reduceIte, mul_one,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, stackedBondMap]
  rw [Finset.sum_eq_single (Fin.natAdd χ₀a a)
    (fun _ _ h ↦ by simp [Matrix.coordinateInclusion, h]) (by simp)]
  rw [Finset.sum_eq_single (Fin.natAdd χ₀b b)
    (fun _ _ h ↦ by simp [Matrix.coordinateInclusion, h]) (by simp)]
  simp [Matrix.coordinateInclusion, mixedEndpointMPOFusionSynthesis,
    mixedEndpointFusionSynthesis, mixedEndpointActedEquiv, ← finSumFinEquiv_apply_right]

section MixedFusionEmbeddings

variable {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)

/-- Left `FusionEndpointEmbedding` of `(A₀, O₀, WF₀)` into `arbitraryPhysicalMixedMPO` for
arbitrary fusion multiplicities `Nf` and action multiplicities `m`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1600–1685. -/
def fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left (hInj₀ : Kraus.IsInjective A₀)
    (hA₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a)) :
    FusionEndpointEmbedding A₀ O₀ WF₀
      (fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (commonPhysicalEmbeddingLeft d₁ D₁ A₀) where
  isometry := commonPhysicalEmbeddingLeft_isometry d₁ D₁ hInj₀
  proj a := (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a i := changeBasis_act_restrict'
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (rotatePhysical_mixedEndpointLeftTensor_polarPosTensor d₁ D₁ hInj₀)
    (mixedEndpointMPO_act_left' (isBiorthogonalDecomposition_polarSupportMPO (hA₀ a)))
    (hA₀ a).letter i
  fusion_restrict _ _ _ _ := mixedFusionSynthesis_restrict_left _ _

/-- Right `FusionEndpointEmbedding` of `(A₁, O₁, WF₁)` into `arbitraryPhysicalMixedMPO` for
arbitrary fusion multiplicities `Nf` and action multiplicities `m`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1600–1685. -/
def fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right (hInj₁ : Kraus.IsInjective A₁)
    (hA₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a)) :
    FusionEndpointEmbedding A₁ O₁ WF₁
      (fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (commonPhysicalEmbeddingRight d₀ D₀ A₁) where
  isometry := commonPhysicalEmbeddingRight_isometry d₀ D₀ hInj₁
  proj a := (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a i := changeBasis_act_restrict'
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (rotatePhysical_mixedEndpointRightTensor_polarPosTensor d₀ D₀ hInj₁)
    (mixedEndpointMPO_act_right' (isBiorthogonalDecomposition_polarSupportMPO (hA₁ a)))
    (hA₁ a).letter i
  fusion_restrict _ _ _ _ := mixedFusionSynthesis_restrict_right _ _

end MixedFusionEmbeddings

/-! ### Constructive pointwise-normal exact-MPS ground path for general fusion symmetries -/

private theorem posSemidef_ground_line' {d D : ℕ} {h : MPOTensor.ChainOperator d 2}
    (hpos : h.PosSemidef) (A : MPSTensor d D)
    (hker : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) =
        Submodule.span ℂ {(WithLp.toLp 2 (mpv (N := N) A))})
    (hfin : ∀ (N : ℕ) (_hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N h).hamiltonian)) = 1) :
    IsUniqueGroundLine h A := by
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (Interaction.translationInvariant N h).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ ↦
      Matrix.LE.le.posSemidef (Interaction.translationInvariant_term_nonneg hpos.nonneg _)
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨v, hvmem, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show LinearMap.ker
      (Matrix.toEuclideanLin (Interaction.translationInvariant N h).hamiltonian) ≠ ⊥ from
      fun hb ↦ zero_ne_one (by have hf := hfin N hN; rwa [hb, finrank_bot] at hf))
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]; exact LinearMap.mem_ker.mp hvmem, hvne⟩
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact hker N hN

/-- **The three-stage canonical parent path furnishes a `FusionPointwiseNormalMPSGroundPath`**
for arbitrary finite fusion categories and arbitrary action multiplicities `m : Fin r → ℕ`, with
uniform bond-dimension bound `D₀ + D₁`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331 and 1582–1692). -/
def arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ m : Fin r → ℕ} [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (T₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (V₀ a) (W₀ a))
    (h₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (T₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b)
            (V₀ b) (V₁ b) (W₀ b) (W₁ b)) Y 2) :
    FusionPointwiseNormalMPSGroundPath
      ((arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ T₀ T₁
        V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar).toFusionGappedPath) where
  bondDimension := D₀ + D₁
  bondDimension_pos := Nat.add_pos_left (NeZero.pos D₀) D₁
  normal_ground_line γ _ := by
    have hInjL : Kraus.IsInjective
        (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) :=
      isInjective_kraus_isometry A₀ _
        (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hInj₀) hInj₀
    have hInjR : Kraus.IsInjective
        (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) :=
      isInjective_kraus_isometry A₁ _
        (commonPhysicalEmbeddingRight_isometry d₀ D₀ hInj₁) hInj₁
    let WFz₀ : ∀ a b c, Fin 0 → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ :=
      fun _ _ _ μ ↦ μ.elim0
    let WFz₁ : ∀ a b c, Fin 0 → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ :=
      fun _ _ _ μ ↦ μ.elim0
    obtain ⟨VL, WL, hActL, -⟩ :=
      (fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ T₀ T₁ WFz₀ WFz₁
        V₀ V₁ W₀ W₁ hInj₀ h₀).exists_exact_action_lMatrix_eq h₀
    obtain ⟨VR, WR, hActR, -⟩ :=
      (fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ T₀ T₁ WFz₀ WFz₁
        V₀ V₁ W₀ W₁ hInj₁ h₁).exists_exact_action_lMatrix_eq h₁
    have hmem : ∀ {d' : ℕ} {O' : ∀ a : Fin r, MPOTensor d' (χ₀ a + χ₁ a)}
        {a b c : MPOTensor.ChainOperator d' 2}
        (P : MPOSymmetricGappedInteractionPath O' a b)
        (Q : MPOSymmetricGappedInteractionPath O' b c) (x : ℝ),
        (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction x = P.interaction t) ∨
        (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction x = Q.interaction t) :=
      fun P Q x ↦ by
        have h : (P.toPath.trans Q.toPath).extend x ∈
            Set.range P.toPath ∪ Set.range Q.toPath := by
          rw [← Path.trans_range, ← Path.extend_range]; exact Set.mem_range_self x
        exact h.imp (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩)
          (fun ⟨t, ht⟩ ↦ ⟨t, t.property, ht.symm⟩)
    let Omix := fun a ↦
      arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)
    have hAttach : ∀ (right : Bool) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ D, 0 < D ∧ D ≤ D₀ + D₁ ∧
          ∃ (A : MPSTensor ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) D)
            (m' : Fin r → ℕ)
            (VA : ∀ a, Fin (m' a) → Matrix (Fin D) (Fin ((χ₀ a + χ₁ a) * D)) ℂ)
            (WA : ∀ a, Fin (m' a) → Matrix (Fin ((χ₀ a + χ₁ a) * D)) (Fin D) ℂ),
            Kraus.IsNormal A ∧
            IsUniqueGroundLine (arbitraryPhysicalEndpointAttachment A₀ A₁ right t) A ∧
            (∀ a, IsBiorthogonalDecomposition (actTensor (Omix a) A)
              (fun _ : Fin (m' a) ↦ A) (VA a) (WA a)) := fun right t ht ↦ by
      cases right
      · exact ⟨D₀, NeZero.pos D₀, Nat.le_add_right D₀ D₁, _, m, VL, WL, hInjL.isNormal,
          posSemidef_ground_line'
            (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ false ht.1) _
            (fun N hN ↦ by
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ false ht.1 hN)
            (fun N hN ↦ arbitraryPhysicalEndpointAttachment_groundSpace_finrank
              A₀ A₁ hInj₀ hInj₁ false ht.1 hN),
          hActL⟩
      · exact ⟨D₁, NeZero.pos D₁, Nat.le_add_left D₁ D₀, _, m, VR, WR, hInjR.isNormal,
          posSemidef_ground_line'
            (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ true ht.1) _
            (fun N hN ↦ by
              simpa only [↓reduceIte] using
                arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ true ht.1 hN)
            (fun N hN ↦ arbitraryPhysicalEndpointAttachment_groundSpace_finrank
              A₀ A₁ hInj₀ hInj₁ true ht.1 hN),
          hActR⟩
    dsimp only [MPOSymmetricGappedInteractionPath.toFusionGappedPath,
      arbitraryPhysicalMixedCanonicalParentPath]
    rcases hmem _ _ γ with ⟨u, _, heq⟩ | ⟨t, ht, heq⟩
    · rw [heq]; rcases hmem _ _ u with ⟨t, ht, heq'⟩ | ⟨t, ht, heq'⟩
      · rw [heq']; exact hAttach false (Set.Icc.one_sub_mem ht)
      · rw [heq']
        by_cases ht0 : t = 0
        · subst ht0; simpa only [arbitraryPhysicalEndpointAttachment_zero, Bool.false_eq_true,
            ↓reduceIte] using hAttach false (Set.left_mem_Icc.mpr zero_le_one)
        · by_cases ht1 : t = 1
          · subst ht1; simpa only [arbitraryPhysicalEndpointAttachment_zero, ↓reduceIte]
              using hAttach true (Set.left_mem_Icc.mpr zero_le_one)
          · exact ⟨D₀ + D₁, Nat.add_pos_left (NeZero.pos D₀) D₁, le_rfl,
              arbitraryPhysicalMixedInterpolation A₀ A₁ t, m,
              fun a μ ↦ mixedEndpointMPOAnalysis (V₀ a μ) (V₁ a μ),
              fun a μ ↦ mixedEndpointMPOSynthesis (W₀ a μ) (W₁ a μ),
              (isInjective_arbitraryPhysicalMixedInterpolation A₀ A₁ hInj₀ hInj₁
                ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).isNormal,
              posSemidef_ground_line' (arbitraryPhysicalMixedInteraction_posSemidef A₀ A₁ t) _
                (fun N hN ↦ arbitraryPhysicalMixedInteraction_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN)
                (fun N hN ↦ arbitraryPhysicalMixedInteraction_groundSpace_finrank
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN),
              fun a ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedInterpolation A₀ A₁
                (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a) (h₀ a) (h₁ a) t⟩
    · rw [heq]; exact hAttach true ht

/-! ### Unified general fusion pointwise exact-MPS phase equivalence, necessity, and sufficiency -/

/-- **Pointwise exact-MPS phase equivalence for general fusion-category MPO symmetries:**
`(A₀, O₀, WF₀)` and `(A₁, O₁, WF₁)` lie in the same pointwise exact-MPS phase when there exist
a common physical space `d`, positive bond dimensions `χ : Fin r → ℕ`, a common fusing MPO
family `(O, VF, WF)`, isometric `FusionEndpointEmbedding`s realizing both endpoints, a continuous
uniformly gapped `O`-symmetric nearest-neighbour interaction path `P` between the embedded
canonical two-site parents, and a `FusionPointwiseNormalMPSGroundPath P`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331); SPC11, §II.F.2. -/
def IsSameFusionMPOPointwiseExactMPSPhase {r d₀ d₁ D₀ D₁ : ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ) :
    Prop :=
  ∃ (d : ℕ) (χ : Fin r → ℕ) (_ : ∀ a, 0 < χ a) (O : ∀ a : Fin r, MPOTensor d (χ a))
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ),
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) ∧
    ∃ (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀) ∧
      Nonempty (FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁) ∧
      ∃ P : FusionMPOSymmetricGappedPath O
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₀ A₀) 2))
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₁ A₁) 2)),
        Nonempty (FusionPointwiseNormalMPSGroundPath P)

/-- A `FusionPointwiseNormalMPSGroundPath` on a common physical space between the canonical
two-site parents of `A₀` and `A₁` directly witnesses `IsSameFusionMPOPointwiseExactMPSPhase`. -/
theorem IsSameFusionMPOPointwiseExactMPSPhase.of_commonSpace
    {r d D₀ D₁ : ℕ} {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (P : FusionMPOSymmetricGappedPath O
      (LinearMap.toMatrix' (parentInteraction A₀ 2))
      (LinearMap.toMatrix' (parentInteraction A₁ 2)))
    (Q : FusionPointwiseNormalMPSGroundPath P) :
    IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O O WF WF := by
  refine ⟨d, χ, hχ, O, VF, WF, hF, 1, 1, ⟨FusionEndpointEmbedding.refl A₀ O WF⟩,
    ⟨FusionEndpointEmbedding.refl A₁ O WF⟩, ?_⟩
  rw [rotatePhysical_one, rotatePhysical_one]
  exact ⟨P, ⟨Q⟩⟩

private theorem isUniqueGroundLine_parent_of_isInjective {d D : ℕ} [NeZero D]
    (B : MPSTensor d D) (hB : Kraus.IsInjective B) :
    IsUniqueGroundLine (LinearMap.toMatrix' (parentInteraction B 2)) B :=
  posSemidef_ground_line' (posSemidef_toMatrix'_parentInteraction B 2) B
    (fun _ hN ↦ hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN)
    (fun N hN ↦ by
      have : NeZero N := ⟨by omega⟩
      rw [hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN]
      refine finrank_span_singleton fun hz ↦ ?_
      obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hB (by omega : 0 < N)
      exact hσ (congrFun (congrArg WithLp.ofLp hz) σ))

private theorem isNormal_rotatePhysical_isometry' {d₀ d D : ℕ} {A : MPSTensor d₀ D}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (hIso : Eᴴ * E = 1) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (rotatePhysical E A) := by
  obtain ⟨L, hL, hInj⟩ := hA
  refine ⟨L, hL, ?_⟩
  have hstep : ∀ j : Fin d₀,
      A j = ∑ i : Fin d, star (E i j) • rotatePhysical E A i := fun j ↦ by
    simp only [rotatePhysical_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hcol : ∀ k : Fin d₀, ∑ i : Fin d, star (E i j) * E i k = if j = k then 1 else 0 :=
      fun k ↦ by
        have := congrFun (congrFun hIso j) k
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp only [← Finset.sum_smul, hcol, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hGen : ∀ (k : ℕ) (σ : Fin k → Fin d₀),
      Kraus.evalWord A (List.ofFn σ) ∈ Kraus.wordSpan (rotatePhysical E A) k := by
    intro k; induction k with
    | zero =>
      intro σ; refine Submodule.subset_span ⟨Fin.elim0, ?_⟩
      simp
    | succ k ih =>
      intro σ
      rw [List.ofFn_succ, Kraus.evalWord_cons, hstep (σ 0), Matrix.sum_mul]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [Matrix.smul_mul]
      refine Submodule.smul_mem _ _ ?_
      have hMul : ∀ Z ∈ Kraus.wordSpan (rotatePhysical E A) k,
          rotatePhysical E A i * Z ∈ Kraus.wordSpan (rotatePhysical E A) (k + 1) := by
        intro Z hZ; induction hZ using Submodule.span_induction with
        | mem _ hY =>
          obtain ⟨τ, rfl⟩ := hY
          refine Submodule.subset_span ⟨Fin.cons i τ, ?_⟩
          simp [List.ofFn_succ, Kraus.evalWord_cons]
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂
        | smul _ _ _ h₁ => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h₁
      exact hMul _ (ih (fun j ↦ σ j.succ))
  have hSub : Kraus.wordSpan A L ≤ Kraus.wordSpan (rotatePhysical E A) L :=
    Submodule.span_le.mpr (by rintro _ ⟨σ, rfl⟩; exact hGen L σ)
  rw [Kraus.IsNBlkInjective] at hInj ⊢
  exact eq_top_iff.mpr (hInj.symm.le.trans hSub)

section FusionEndpointNecessity

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}

/-- **Unconditional multiplicity invariance for `IsSameFusionMPOPointwiseExactMPSPhase`:**
any two one-site injective endpoints in the same general fusion-category pointwise exact-MPS phase
have equal single-block action multiplicities `m₀ = m₁`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`). -/
theorem IsSameFusionMPOPointwiseExactMPSPhase.actionMultiplicity_eq {m₀ m₁ : Fin r → ℕ}
    {VA₀ : ∀ a, Fin (m₀ a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m₀ a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m₁ a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m₁ a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m₀ a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m₁ a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O₀ O₁ WF₀ WF₁) :
    m₀ = m₁ := by
  rcases hPhase with ⟨d, χ, -, O, -, WF, -, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  have hInj₀' := isInjective_kraus_isometry A₀ E₀ emb₀.isometry hInj₀
  have hInj₁' := isInjective_kraus_isometry A₁ E₁ emb₁.isometry hInj₁
  obtain ⟨VA₀', WA₀', hAct₀', -⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', -⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEnd₁' : IsUniqueGroundLine (P.interaction (1 : unitInterval))
      (rotatePhysical E₁ A₁) := by
    change IsUniqueGroundLine (P.interaction 1) (rotatePhysical E₁ A₁)
    rw [P.interaction_one]; exact isUniqueGroundLine_parent_of_isInjective _ hInj₁'
  exact (Q.actionMultiplicity_eq_of_zero
    (isUniqueGroundLine_parent_of_isInjective _ hInj₀') hAct₀' 1 hEnd₁' hAct₁').symm

/-- **Unconditional orbit-space path continuity for `IsSameFusionMPOPointwiseExactMPSPhase`:**
any two one-site injective endpoints in the same general fusion-category pointwise exact-MPS phase
admit a continuous path in the quotient orbit space `SingleBlockLSymbolOrbit Nf m` connecting their
endpoint single-block action `L`-symbol gauge classes.
Source: GLM23, `arXiv:2203.12563v3`, §5; SPC11, §II.F.2. -/
theorem IsSameFusionMPOPointwiseExactMPSPhase.exists_continuous_orbit_path {m : Fin r → ℕ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ∃ Lpath : unitInterval → SingleBlockLSymbols Nf m,
      Lpath 0 = singleBlockActionLMatrix WF₀ VA₀ WA₀ ∧
      Lpath 1 = singleBlockActionLMatrix WF₁ VA₁ WA₁ ∧
      Continuous (fun t ↦ Quotient.mk (SingleBlockLSymbolGaugeEquiv.setoid Nf m) (Lpath t)) := by
  rcases hPhase with
    ⟨d, χ, hχ, O, VF, WF, hF, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  have hInj₀' := isInjective_kraus_isometry A₀ E₀ emb₀.isometry hInj₀
  have hInj₁' := isInjective_kraus_isometry A₁ E₁ emb₁.isometry hInj₁
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  obtain ⟨Lpath, h0, h1, -, hCont⟩ := Q.exists_continuous_orbit_path hχ VF WF hF
    hInj₀'.isNormal hInj₁'.isNormal (isUniqueGroundLine_parent_of_isInjective _ hInj₀')
    (isUniqueGroundLine_parent_of_isInjective _ hInj₁') hAct₀' hAct₁'
  exact ⟨Lpath, h0.trans hL₀', h1.trans hL₁', hCont⟩

end FusionEndpointNecessity

namespace FusionPointwiseNormalMPSGroundPath

/-- **Embedded varying-bond local-rigidity invariance:** given two `FusionEndpointEmbedding`s into
a common ambient `(O, VF, WF)` carrying a `FusionPointwiseNormalMPSGroundPath` between the embedded
ground lines, if a `LocallyRigidSingleBlockLSymbols` set `S` contains
`RealizedSingleBlockLSymbols O WF m`, then the original endpoint `actionLMatrix`s satisfy
`MPOTensor.ActionLMatrixGaugeEquiv`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (line 1551); SPC11, §II.F.2. -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
    (emb₁ : FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    {S : Set (SingleBlockLSymbols Nf m)} (hSub : RealizedSingleBlockLSymbols O WF m ⊆ S)
    (hRigid : LocallyRigidSingleBlockLSymbols S) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hGauge := Q.singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid hχ VF WF hF
    (isNormal_rotatePhysical_isometry' emb₀.isometry hA₀)
    (isNormal_rotatePhysical_isometry' emb₁.isometry hA₁)
    hEnd₀ hEnd₁ hAct₀' hAct₁' hSub hRigid
  rw [hL₀', hL₁'] at hGauge
  exact (singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv
    WF₀ VA₀ WA₀ WF₁ VA₁ WA₁).mp hGauge

end FusionPointwiseNormalMPSGroundPath

section FusionSufficiency

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
  (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a,
    IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
      (VA₀ a) (WA₀ a))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a,
    IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
      (VA₁ a) (WA₁ a))

include VF₀ VF₁ hInj₀ hInj₁ hF₀ hA₀ hF₁ hA₁

/-- **General fusion-category sufficiency under union adjoint closure:** for arbitrary fusion
multiplicities `Nf` and arbitrary action multiplicities `m`, two one-site injective endpoints with
equal raw `actionLMatrix` and union-adjoint-closed two-site boundary ranges of the common MPO
family satisfy `IsSameFusionMPOPointwiseExactMPSPhase`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331 and 1582–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhase_of_union_adjoint
    (hχ : ∀ a, 0 < χ₀ a + χ₁ a)
    (hL : ∀ a b,
      actionLMatrix (D := fun _ : Fin 1 ↦ D₀) (M := fun c _ _ ↦ m c) WF₀
          (fun c _ _ ↦ VA₀ c) (fun c _ _ ↦ WA₀ c) a b 0 0 =
        actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁ c) (fun c _ _ ↦ WA₁ c) a b 0 0)
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁ a)
            (WA₀ a) (WA₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ b) (O₁ b)
            (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)) Y 2) :
    IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O₀ O₁ WF₀ WF₁ :=
  ⟨(((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁, fun a ↦ χ₀ a + χ₁ a, hχ,
    fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁
      (NeZero.pos D₀) (NeZero.pos D₁) a b (hL a b),
    commonPhysicalEmbeddingLeft d₁ D₁ A₀, commonPhysicalEmbeddingRight d₀ D₀ A₁,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁ WA₀ WA₁ hInj₀ hA₀⟩,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁ WA₀ WA₁ hInj₁ hA₁⟩,
    (arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
      hInj₀ hInj₁ hA₀ hA₁ hstar).toFusionGappedPath,
    ⟨arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise A₀ A₁ O₀ O₁
      VA₀ VA₁ WA₀ WA₁ hInj₀ hInj₁ hA₀ hA₁ hstar⟩⟩

/-- **General fusion-category sufficiency from `ActionLMatrixGaugeEquiv` (multiplicity one, scalar
physical Gram):** for any finite fusion category `Nf`, two one-site injective scalar-Gram endpoints
with multiplicity-one periodic-adjoint normal MPOs satisfying `ActionLMatrixGaugeEquiv` lie in the
same `IsSameFusionMPOPointwiseExactMPSPhase`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1582–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhase_of_scalarGram
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hL : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)) :
    IsSameFusionMPOPointwiseExactMPSPhase A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  have h1 : ∀ a (_ : Fin 1), IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : (_ : Fin 1) × Fin (m a) ↦ A₁) (fun q ↦ VA₁ a q.2) (fun q ↦ WA₁ a q.2) :=
    fun a _ ↦ ⟨fun q ↦ (hA₁ a).retract q.2,
      fun q₁ q₂ hq ↦ (hA₁ a).orthogonal q₁.2 q₂.2 fun h2 ↦ hq (by
        cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2)),
      fun p ↦ by rw [(hA₁ a).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  obtain ⟨VA₁b, WA₁b, hA₁b, hLb⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv
    (O₁ := O₁) (A₁ := fun _ : Fin 1 ↦ A₁) h1 hL
  let VA₁' := fun a ↦ VA₁b a 0 0
  let WA₁' := fun a ↦ WA₁b a 0 0
  have hA₁' : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁' a) (WA₁' a) := fun a ↦
    ⟨fun i ↦ (hA₁b a 0).retract ⟨0, i⟩,
     fun i j hij ↦ (hA₁b a 0).orthogonal ⟨0, i⟩ ⟨0, j⟩ fun h' ↦
       hij (by simpa using h'),
     fun p ↦ by rw [(hA₁b a 0).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  have hL' : ∀ a b,
      actionLMatrix (D := fun _ : Fin 1 ↦ D₀) (M := fun c _ _ ↦ m c) WF₀
          (fun c _ _ ↦ VA₀ c) (fun c _ _ ↦ WA₀ c) a b 0 0 =
        actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁' c) (fun c _ _ ↦ WA₁' c) a b 0 0 := fun a b ↦ by
    rw [show (fun c (_ _ : Fin 1) ↦ VA₁' c) = VA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y],
        show (fun c (_ _ : Fin 1) ↦ WA₁' c) = WA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]]
    exact hLb a b 0 0
  exact isSameFusionMPOPointwiseExactMPSPhase_of_union_adjoint A₀ A₁ O₀ O₁
    VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hInj₀ hInj₁ hF₀ hA₀ hF₁ hA₁'
    (fun a ↦ Nat.add_pos_left (hDim₀ a) (χ₁ a)) hL'
    (union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ O₀ O₁
      VA₀ VA₁' WA₀ WA₁' hlam₀ hlam₁ hGram₀ hGram₁ hm hA₀ hA₁' hdual
      hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁)

end FusionSufficiency

end MPSTensor.MPOSymmetry
