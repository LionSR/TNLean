/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfAxioms
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfOneSite
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPOAction
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan

/-!
# Unconditional multi-block invertible / bond-dimension-1 BNS C*-weak-Hopf realization

For arbitrary multi-block `JointMixedFusionData` (`r, s ≥ 1`) with bond-dimension-1
(`χ₀ = χ₁ = 1`) unitary endpoint MPOs, isometric action maps (`VA = WAᴴ`), and permutation
block-action multiplicities (`∀ a y, ∑ x, M a x y = 1` and `∀ a x, ∑ y, M a x y = 1`), proves
all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms hold unconditionally:

* `JointMixedFusionData.sum_N_eq_one_of_bondDim_one`: group-like fusion `∑ c, N a b c = 1`.
* `JointMixedFusionData.coproduct_conjTranspose_of_bondDim_one`: star-compatibility of the mixed
  coproduct `Δ(Xᴴ) = Δ(X)ᴴ` from cross-endpoint action-L consistency (`D.hL`).
* `JointMixedFusionData.exists_unitaryBondGauge_of_bondDim_one`: existence of a unitary bond gauge
  `U a` intertwining `physicalAdjointTensor (D.jointMPO a)` with `D.jointMPO (D.dual a)`.
* `JointMixedFusionData.oneSiteIsometry_of_bondDim_one`: one-site sector row and column isometry.
* `JointMixedFusionData.weakHopfAxioms_of_bondDim_one`: all 15 BNS C\*-weak-Hopf axioms
  unconditionally for arbitrary `s ≥ 1` blocks.

**Scope restriction (bond-dimension-1 permutation regime):**
`weakHopfAxioms_of_bondDim_one` discharges all 15 BNS C\*-weak-Hopf axioms unconditionally for
invertible / finite-group (`χ₀ = χ₁ = 1`) permutation actions; for non-invertible unequal-dimension
module categories, the unweighted antipode `S(X) = (σ X)ᴴ` is obstructed by the multiplicity-sum
trace identities (`JointMixedWeakHopfObstruction`). Documented in
`docs/paper-gaps/glm23_block_injective_mixed_path.tex` and
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B.
* Molnár et al., arXiv:2204.05940v1, Sections 4 and 6.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker TensorProduct ComplexOrder
open MPOTensor (CompleteZipperFusionFamily physicalAdjointTensor mulTensor actTensor kronId idKron
  mulTensorAssocMatrix mulTensorAssocInvMatrix sequentialActionAnalysis sequentialActionSynthesis
  fusionThenActionSynthesis sequentialActionPathEquiv fusionActionPathEquiv
  SequentialActionMultiplicity FusionActionMultiplicity actionLMatrix)

noncomputable section

namespace MPSTensor.MPOSymmetry

namespace JointMixedFusionData
variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

private theorem slice_mul_conjTranspose_bondDim_one {d χ : ℕ} {T : MPOTensor d χ} (hχ : χ = 1)
    (hRow : ∀ i j, ∑ k, T (i, k) * (T (j, k))ᴴ = if i = j then 1 else 0) :
    (Matrix.of fun p q : Fin d ↦ T (p, q) ⟨0, hχ ▸ Nat.zero_lt_one⟩ ⟨0, hχ ▸ Nat.zero_lt_one⟩) *
      (Matrix.of fun p q : Fin d ↦
        T (p, q) ⟨0, hχ ▸ Nat.zero_lt_one⟩ ⟨0, hχ ▸ Nat.zero_lt_one⟩)ᴴ = 1 := by
  let z : Fin χ := ⟨0, hχ ▸ Nat.zero_lt_one⟩
  ext p q; have h := congrFun (congrFun (hRow p q) z) z
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.ite_apply,
    Matrix.one_apply, Matrix.zero_apply] at h
  simp_rw [Fintype.sum_eq_single z fun a ha ↦ absurd (Fin.ext (by omega)) ha] at h
  rw [Matrix.mul_apply]; simpa [Matrix.one_apply] using h

private theorem oneSite_col_of_row_bondDim_one {d χ : ℕ} {T : MPOTensor d χ} (hχ : χ = 1)
    (hRow : ∀ i j, ∑ k, T (i, k) * (T (j, k))ᴴ = if i = j then 1 else 0) (i j : Fin d) :
    ∑ k, (T (k, i))ᴴ * T (k, j) = if i = j then 1 else 0 := by
  let z : Fin χ := ⟨0, hχ ▸ Nat.zero_lt_one⟩
  have h1 := mul_eq_one_comm.mp (slice_mul_conjTranspose_bondDim_one hχ hRow)
  have h := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply] at h
  ext α β; rw [Fin.ext (by omega : α.val = z.val), Fin.ext (by omega : β.val = z.val)]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.ite_apply,
    Matrix.one_apply, Matrix.zero_apply]
  simp_rw [Fintype.sum_eq_single z fun a ha ↦ absurd (Fin.ext (by omega)) ha]; exact h

private theorem unique_of_sum_eq_one {ι : Type*} [Fintype ι] {f : ι → ℕ} (h : ∑ i, f i = 1) :
    ∃ i₀, f i₀ = 1 ∧ ∀ i, i ≠ i₀ → f i = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
  have h1 : f i₀ = 1 := le_antisymm
    (by rw [← h]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    (Nat.pos_of_ne_zero hi₀)
  refine ⟨i₀, h1, fun i hi ↦ ?_⟩
  have := Finset.add_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    (Finset.mem_univ i₀) hi; omega

/-- Bond-dimension-1 unitary endpoint MPOs satisfy group-like fusion `∑ c, D.N a b c = 1`.
Source: GLM23, Section 5. -/
theorem sum_N_eq_one_of_bondDim_one (hχ₀ : ∀ a, D.χ₀ a = 1)
    (hO₀ : ∀ a i j, ∑ k, D.O₀ a (i, k) * (D.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (a b : Fin r) : ∑ c, D.N a b c = 1 := by
  have hle : ∑ c, D.N a b c ≤ 1 := by
    let A := CompleteZipperFusionFamily.biorthogonalAnalysis (D := D.χ₀) (D.VF₀ a b)
    let S := CompleteZipperFusionFamily.biorthogonalSynthesis (D := D.χ₀) (D.WF₀ a b)
    have hAS : A * S = 1 :=
      CompleteZipperFusionFamily.biorthogonalAnalysis_mul_synthesis (D.hF₀ a b)
    let u₀ : Fin (D.χ₀ a) × Fin (D.χ₀ b) := (⟨0, hχ₀ a ▸ one_pos⟩, ⟨0, hχ₀ b ▸ one_pos⟩)
    have hu (u : Fin (D.χ₀ a) × Fin (D.χ₀ b)) : u = u₀ :=
      Prod.ext (Fin.ext (by have := hχ₀ a; omega)) (Fin.ext (by have := hχ₀ b; omega))
    have hsub : Subsingleton ((c : Fin r) × (Fin (D.N a b c) × Fin (D.χ₀ c))) := ⟨fun p q ↦ by
      by_contra hpq
      have hpp := congrFun (congrFun hAS p) p; have hqq := congrFun (congrFun hAS q) q
      have hpq' := congrFun (congrFun hAS p) q
      rw [Matrix.mul_apply, Fintype.sum_eq_single u₀ fun u h ↦ absurd (hu u) h] at hpp hqq hpq'
      simp only [Matrix.one_apply, ↓reduceIte, hpq] at hpp hqq hpq'
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one hpp) (right_ne_zero_of_mul_eq_one hqq) hpq'⟩
    simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hχ₀, mul_one] using
      Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hne : ∑ c, D.N a b c ≠ 0 := by
    intro h0; obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
    have hd₀ := pos_of_wordTupleSpanTop_one D.hSpan₀ x₀ (D.hD₀ x₀)
    have hN0 (c : Fin r) : D.N a b c = 0 := (Finset.sum_eq_zero_iff.mp h0) c (Finset.mem_univ c)
    have hm0 (i j : Fin d₀) : mulTensor (D.O₀ a) (D.O₀ b) (i, j) = 0 := by
      rw [(D.hF₀ a b).letter (i, j)]
      exact Finset.sum_eq_zero fun q _ ↦ Fin.elim0 (hN0 q.1 ▸ q.2)
    let z₀ : Fin (D.χ₀ a) := ⟨0, hχ₀ a ▸ one_pos⟩; let z₁ : Fin (D.χ₀ b) := ⟨0, hχ₀ b ▸ one_pos⟩
    let Ua : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.of fun i j ↦ D.O₀ a (i, j) z₀ z₀
    let Ub : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.of fun i j ↦ D.O₀ b (i, j) z₁ z₁
    have hUa : Ua * Uaᴴ = 1 := slice_mul_conjTranspose_bondDim_one (hχ₀ a) (hO₀ a)
    have hUb : Ub * Ubᴴ = 1 := slice_mul_conjTranspose_bondDim_one (hχ₀ b) (hO₀ b)
    have hab0 : Ua * Ub = 0 := by
      ext i j; have h := congrFun (congrFun (hm0 i j) (finProdFinEquiv (z₀, z₁)))
        (finProdFinEquiv (z₀, z₁))
      simp only [mulTensor, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, Matrix.zero_apply] at h; rw [Matrix.mul_apply]; exact h
    have h10 : (1 : Matrix (Fin d₀) (Fin d₀) ℂ) = 0 := calc
      (1 : Matrix (Fin d₀) (Fin d₀) ℂ) = Ua * (Ub * Ubᴴ) * Uaᴴ := by rw [hUb, Matrix.mul_one, hUa]
      _ = (Ua * Ub) * Ubᴴ * Uaᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hab0, Matrix.zero_mul, Matrix.zero_mul]
    simpa using congrFun (congrFun h10 ⟨0, hd₀⟩) ⟨0, hd₀⟩
  omega

private theorem dim_eq_of_perm_bondDim_one (hχ₀ : ∀ a, D.χ₀ a = 1) (hχ₁ : ∀ a, D.χ₁ a = 1)
    (hM_col : ∀ a y, ∑ x, D.M a x y = 1) (hM_row : ∀ a x, ∑ y, D.M a x y = 1)
    (a : Fin r) (x y : Fin s) (hM : 0 < D.M a x y) : D₀ y = D₀ x ∧ D₁ y = D₁ x := by
  choose π hπ hπ0 using fun x' ↦ unique_of_sum_eq_one (hM_row a x')
  have hπ_bij : Function.Bijective π := Finite.injective_iff_bijective.mp fun x₁ x₂ h ↦ by
    by_contra hne
    have h2 := Finset.add_le_sum (f := fun x' ↦ D.M a x' (π x₁)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ x₁) (Finset.mem_univ x₂) hne
    rw [hπ x₁, h, hπ x₂] at h2; have := hM_col a (π x₂); omega
  have huniq : y = π x := by_contra fun hne ↦ by have := hπ0 x y hne; omega
  have hle_ret {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℂ} {W : Matrix (Fin m) (Fin n) ℂ}
      (hVW : V * W = 1) : n ≤ m := by
    have hinj : Function.Injective (Matrix.mulVecLin W) := fun v₁ v₂ hv ↦ by
      simpa only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hVW, Matrix.mulVecLin_one,
        LinearMap.id_apply] using congrArg (Matrix.mulVecLin V) hv
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
  have hle₀ (x') : D₀ (π x') ≤ D₀ x' := by
    simpa [hχ₀ a] using hle_ret ((D.hA₀ a x').retract ⟨π x', ⟨0, by rw [hπ x']; exact one_pos⟩⟩)
  have hle₁ (x') : D₁ (π x') ≤ D₁ x' := by
    simpa [hχ₁ a] using hle_ret ((D.hA₁ a x').retract ⟨π x', ⟨0, by rw [hπ x']; exact one_pos⟩⟩)
  subst huniq
  exact ⟨(Finset.sum_eq_sum_iff_of_le fun x' _ ↦ hle₀ x').mp
      (Fintype.sum_bijective π hπ_bij _ _ fun _ ↦ rfl) x (Finset.mem_univ x),
    (Finset.sum_eq_sum_iff_of_le fun x' _ ↦ hle₁ x').mp
      (Fintype.sum_bijective π hπ_bij _ _ fun _ ↦ rfl) x (Finset.mem_univ x)⟩

private theorem right_inv_of_dim_eq {n m : ℕ} (hnm : n = m)
    {V : Matrix (Fin n) (Fin m) ℂ} {W : Matrix (Fin m) (Fin n) ℂ} (hVW : V * W = 1) :
    W * V = 1 := by subst hnm; exact mul_eq_one_comm.mp hVW

private theorem fusionSynthesis_norm_eq_actionL_norm {d' : ℕ} {D' : Fin s → ℕ} {χ' : Fin r → ℕ}
    {A' : ∀ x, MPSTensor d' (D' x)} {O' : ∀ a, MPOTensor d' (χ' a)}
    {VF' : ∀ a b c, Fin (D.N a b c) → Matrix (Fin (χ' c)) (Fin (χ' a * χ' b)) ℂ}
    {WF' : ∀ a b c, Fin (D.N a b c) → Matrix (Fin (χ' a * χ' b)) (Fin (χ' c)) ℂ}
    {VA' : ∀ a x y, Fin (D.M a x y) → Matrix (Fin (D' y)) (Fin (χ' a * D' x)) ℂ}
    {WA' : ∀ a x y, Fin (D.M a x y) → Matrix (Fin (χ' a * D' x)) (Fin (D' y)) ℂ}
    (a b c₀ : Fin r) (μ₀ : Fin (D.N a b c₀)) (x₀ y : Fin s) (hM_c : 0 < D.M c₀ x₀ y)
    (p : SequentialActionMultiplicity D.M a b x₀ y)
    (hSpan' : MPSTensor.WordTupleSpanTop A' 1) (hD' : ∀ x, 0 < D' x)
    (hF' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O' a) (O' b))
      (fun q : Σ c, Fin (D.N a b c) ↦ O' q.1) (fun q ↦ VF' a b q.1 q.2)
      (fun q ↦ WF' a b q.1 q.2))
    (hA' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O' a) (A' x))
      (fun q : Σ y, Fin (D.M a x y) ↦ A' q.1) (fun q ↦ VA' a x q.1 q.2)
      (fun q ↦ WA' a x q.1 q.2))
    (hIso' : ∀ a x y μ, VA' a x y μ = (WA' a x y μ)ᴴ)
    (hχ' : ∀ a, χ' a = 1) (hd_eq : D' y = D' x₀) :
    let q₀ : FusionActionMultiplicity D.N D.M a b x₀ y := ⟨c₀, ⟨0, hM_c⟩, μ₀⟩
    let w' := WF' a b c₀ μ₀ (finProdFinEquiv (⟨0, hχ' a ▸ one_pos⟩,
      ⟨0, hχ' b ▸ one_pos⟩)) ⟨0, hχ' c₀ ▸ one_pos⟩
    star w' * w' = star (actionLMatrix WF' VA' WA' a b x₀ y p q₀) *
      actionLMatrix WF' VA' WA' a b x₀ y p q₀ := by
  intro q₀ w'
  have hcross := MPOTensor.actionLMatrix_cross VF' WF' VA' WA' hF' hA'
    (fun x ↦ (hSpan'.isInjective_one x).isNormal) hD' a b x₀ y p q₀
  set SA := sequentialActionAnalysis VA' a b x₀ (sequentialActionPathEquiv a b x₀ ⟨y, p⟩)
  set SS := sequentialActionSynthesis WA' a b x₀ (sequentialActionPathEquiv a b x₀ ⟨y, p⟩)
  set FS := fusionThenActionSynthesis WF' WA' a b x₀ (fusionActionPathEquiv a b x₀ ⟨y, q₀⟩)
  have hSS : SS = SAᴴ := by
    have hIdK {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (idKron k M)ᴴ = idKron k Mᴴ := by
      ext i j; simp [idKron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, eq_comm]; split_ifs <;> simp
    have hAss {n₁ n₂ n₃ : ℕ} :
        (mulTensorAssocInvMatrix n₁ n₂ n₃)ᴴ = mulTensorAssocMatrix n₁ n₂ n₃ := by
      ext i j; simp [mulTensorAssocInvMatrix, mulTensorAssocMatrix, PEquiv.toMatrix_apply,
        Matrix.conjTranspose_apply, eq_comm, Equiv.eq_symm_apply]
    simp only [SA, SS, sequentialActionAnalysis, sequentialActionSynthesis,
      Matrix.conjTranspose_mul, hAss, hIdK, hIso', Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hSA_unit : SAᴴ * SA = 1 := right_inv_of_dim_eq
    (show D' y = χ' a * χ' b * D' x₀ by rw [hχ' a, hχ' b, one_mul, one_mul, hd_eq])
    (by rw [← hSS]
        exact (MPOTensor.sequentialAction_isBiorthogonal VA' WA' hA' a b x₀).retract _)
  have hK_sq : (kronId (WF' a b c₀ μ₀) (D' x₀))ᴴ * kronId (WF' a b c₀ μ₀) (D' x₀) =
      (star w' * w') • 1 := by
    have hWF_sq : (WF' a b c₀ μ₀)ᴴ * WF' a b c₀ μ₀ = (star w' * w') • 1 := by
      ext i j
      have hi : i = ⟨0, hχ' c₀ ▸ one_pos⟩ := Fin.ext (by have := hχ' c₀; omega)
      have hj : j = ⟨0, hχ' c₀ ▸ one_pos⟩ := Fin.ext (by have := hχ' c₀; omega)
      subst hi; subst hj; rw [Matrix.mul_apply, Fintype.sum_eq_single
        (finProdFinEquiv (⟨0, hχ' a ▸ one_pos⟩, ⟨0, hχ' b ▸ one_pos⟩)) fun u hu ↦ by
          obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective u
          exact absurd (congrArg finProdFinEquiv (Prod.ext (Fin.ext (by have := hχ' a; omega))
            (Fin.ext (by have := hχ' b; omega)))) hu]; simp [w', Matrix.conjTranspose_apply]
    have hKh : (kronId (WF' a b c₀ μ₀) (D' x₀))ᴴ = kronId (WF' a b c₀ μ₀)ᴴ (D' x₀) := by
      ext i j; simp [kronId, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, eq_comm]; split_ifs <;> simp
    rw [hKh, MPOTensor.kronId_mul, hWF_sq]; ext i j
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [kronId, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
  have hFS_sq : FSᴴ * FS = (star w' * w') • 1 := by
    change (kronId (WF' a b c₀ μ₀) (D' x₀) * WA' c₀ x₀ y ⟨0, hM_c⟩)ᴴ *
      (kronId (WF' a b c₀ μ₀) (D' x₀) * WA' c₀ x₀ y ⟨0, hM_c⟩) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (kronId _ _)ᴴ, hK_sq,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← hIso',
      (hA' c₀ x₀).retract ⟨y, ⟨0, hM_c⟩⟩]; rfl
  set L : ℂ := actionLMatrix WF' VA' WA' a b x₀ y p q₀
  let M : Matrix (Fin (D' y)) (Fin (D' y)) ℂ := SA * FS
  have hEq : (star w' * w') • (1 : Matrix (Fin (D' y)) (Fin (D' y)) ℂ) = (star L * L) • 1 := by
    calc _ = Mᴴ * M := by
          change _ = (SA * FS)ᴴ * (SA * FS)
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc SAᴴ SA, hSA_unit,
            Matrix.one_mul, hFS_sq]; rfl
      _ = (L • 1)ᴴ * (L • 1) := by rw [show M = L • 1 from hcross]
      _ = (star L * L) • 1 := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, smul_smul]
  simpa using congrFun (congrFun hEq ⟨0, hD' y⟩) ⟨0, hD' y⟩

/-- For bond-dimension-1 unitary endpoint MPOs with isometric action maps and permutation
multiplicities, cross-endpoint consistency of the action-L matrices (`D.hL`) forces the mixed
coproduct to commute with conjugate transpose: `Δ(Xᴴ) = Δ(X)ᴴ`.
Source: GLM23, Section 5 and Appendix B. -/
theorem coproduct_conjTranspose_of_bondDim_one (hχ₀ : ∀ a, D.χ₀ a = 1) (hχ₁ : ∀ a, D.χ₁ a = 1)
    (hO₀ : ∀ a i j, ∑ k, D.O₀ a (i, k) * (D.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hIsoA₀ : ∀ a x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (hM_col : ∀ a y, ∑ x, D.M a x y = 1) (hM_row : ∀ a x, ∑ y, D.M a x y = 1)
    (X : D.blockedFusionFamily.BoundarySpace) (a b : Fin r) :
    D.blockedFusionFamily.coproduct (fun c ↦ (X c)ᴴ) a b =
      (D.blockedFusionFamily.coproduct X a b)ᴴ := by
  obtain ⟨c₀, hc₀1, hN0⟩ := unique_of_sum_eq_one (D.sum_N_eq_one_of_bondDim_one hχ₀ hO₀ a b)
  let μ₀ : Fin (D.N a b c₀) := ⟨0, by omega⟩
  have hμ₀ (μ : Fin (D.N a b c₀)) : μ = μ₀ := Fin.ext (by omega)
  let z0 (c : Fin r) : Fin (D.χ₀ c) := ⟨0, hχ₀ c ▸ one_pos⟩
  let z1 (c : Fin r) : Fin (D.χ₁ c) := ⟨0, hχ₁ c ▸ one_pos⟩
  have hz0 (c : Fin r) (u : Fin (D.χ₀ c)) : u = z0 c := Fin.ext (by have := hχ₀ c; omega)
  have hz1 (c : Fin r) (u : Fin (D.χ₁ c)) : u = z1 c := Fin.ext (by have := hχ₁ c; omega)
  let w₀ := D.WF₀ a b c₀ μ₀ (finProdFinEquiv (z0 a, z0 b)) (z0 c₀)
  let v₀ := D.VF₀ a b c₀ μ₀ (z0 c₀) (finProdFinEquiv (z0 a, z0 b))
  let w₁ := D.WF₁ a b c₀ μ₀ (finProdFinEquiv (z1 a, z1 b)) (z1 c₀)
  let v₁ := D.VF₁ a b c₀ μ₀ (z1 c₀) (finProdFinEquiv (z1 a, z1 b))
  have hret1 {χ' : Fin r → ℕ} (hχ' : ∀ c, χ' c = 1)
      {V : Matrix (Fin (χ' c₀)) (Fin (χ' a * χ' b)) ℂ}
      {W : Matrix (Fin (χ' a * χ' b)) (Fin (χ' c₀)) ℂ} (hVW : V * W = 1) :
      V ⟨0, hχ' c₀ ▸ one_pos⟩ (finProdFinEquiv (⟨0, hχ' a ▸ one_pos⟩, ⟨0, hχ' b ▸ one_pos⟩)) *
      W (finProdFinEquiv (⟨0, hχ' a ▸ one_pos⟩, ⟨0, hχ' b ▸ one_pos⟩))
        ⟨0, hχ' c₀ ▸ one_pos⟩ = 1 := by
    have h := congrFun (congrFun hVW ⟨0, hχ' c₀ ▸ one_pos⟩) ⟨0, hχ' c₀ ▸ one_pos⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single
      (finProdFinEquiv (⟨0, hχ' a ▸ one_pos⟩, ⟨0, hχ' b ▸ one_pos⟩)) fun u hu ↦ by
      obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact absurd (congrArg finProdFinEquiv (Prod.ext (Fin.ext (by have := hχ' a; omega))
        (Fin.ext (by have := hχ' b; omega)))) hu] at h; simpa using h
  have hv₀w₀ : v₀ * w₀ = 1 := hret1 hχ₀ ((D.hF₀ a b).retract ⟨c₀, μ₀⟩)
  have hv₁w₁ : v₁ * w₁ = 1 := hret1 hχ₁ ((D.hF₁ a b).retract ⟨c₀, μ₀⟩)
  have hww : star w₀ * w₀ = star w₁ * w₁ := by
    obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
    obtain ⟨z, hzb, _⟩ := unique_of_sum_eq_one (hM_row b x₀)
    obtain ⟨y, hya, _⟩ := unique_of_sum_eq_one (hM_row a z)
    let p : SequentialActionMultiplicity D.M a b x₀ y := ⟨z, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
    have hLinv := MPOTensor.actionLMatrix_inverse D.VF₀ D.WF₀ D.VA₀ D.WA₀ D.hF₀ D.hA₀
      (fun x ↦ (D.hSpan₀.isInjective_one x).isNormal) D.hD₀ a b x₀ y one_pos D.hSpan₀
    have ⟨q, _⟩ : ∃ q : FusionActionMultiplicity D.N D.M a b x₀ y, True := by
      by_contra hne; push Not at hne
      have h1 := congrFun (congrFun hLinv.1 p) p
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun q _ ↦ (hne q).elim] at h1; simp at h1
    have hqc : q.1 = c₀ := by_contra fun hne ↦ Fin.elim0 (hN0 _ hne ▸ q.2.2)
    have hM_c : 0 < D.M c₀ x₀ y := hqc ▸ (Fin.pos q.2.1)
    let q₀ : FusionActionMultiplicity D.N D.M a b x₀ y := ⟨c₀, ⟨0, hM_c⟩, μ₀⟩
    have hdz := D.dim_eq_of_perm_bondDim_one hχ₀ hχ₁ hM_col hM_row b x₀ z (by omega)
    have hdy := D.dim_eq_of_perm_bondDim_one hχ₀ hχ₁ hM_col hM_row a z y (by omega)
    rw [D.fusionSynthesis_norm_eq_actionL_norm a b c₀ μ₀ x₀ y hM_c p D.hSpan₀ D.hD₀ D.hF₀ D.hA₀
        hIsoA₀ hχ₀ (hdy.1.trans hdz.1),
      D.fusionSynthesis_norm_eq_actionL_norm a b c₀ μ₀ x₀ y hM_c p D.hSpan₁ D.hD₁ D.hF₁ D.hA₁
        hIsoA₁ hχ₁ (hdy.2.trans hdz.2), D.hL a b x₀ y]
  have hratio : w₀ * v₁ = star (w₁ * v₀) := calc
    w₀ * v₁ = (w₀ * v₁) * (star w₀ * star v₀) := by
        rw [← star_mul, hv₀w₀, star_one, mul_one]
    _ = (star w₀ * w₀) * (v₁ * star v₀) := by ring
    _ = (star w₁ * w₁) * (v₁ * star v₀) := by rw [hww]
    _ = (v₁ * w₁) * (star v₀ * star w₁) := by ring
    _ = star (w₁ * v₀) := by rw [hv₁w₁, one_mul, star_mul]
  ext ⟨x, y⟩ ⟨x', y'⟩
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x'; obtain ⟨y', rfl⟩ := finSumFinEquiv.surjective y'
  have hcop_eval (Y : D.blockedFusionFamily.BoundarySpace) (p₁ : Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a))
      (q₁ : Fin (D.χ₀ b) ⊕ Fin (D.χ₁ b)) (p₂ : Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a))
      (q₂ : Fin (D.χ₀ b) ⊕ Fin (D.χ₁ b)) :
      D.blockedFusionFamily.coproduct Y a b (finSumFinEquiv p₁, finSumFinEquiv q₁)
        (finSumFinEquiv p₂, finSumFinEquiv q₂) =
        (mixedEndpointMPOFusionSynthesis (D.WF₀ a b c₀ μ₀) (D.WF₁ a b c₀ μ₀) * Y c₀ *
          mixedEndpointMPOFusionAnalysis (D.VF₀ a b c₀ μ₀) (D.VF₁ a b c₀ μ₀))
          (finProdFinEquiv (finSumFinEquiv p₁, finSumFinEquiv q₁))
          (finProdFinEquiv (finSumFinEquiv p₂, finSumFinEquiv q₂)) := by
    rw [CompleteZipperFusionFamily.coproduct_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Fintype.sum_eq_single c₀ fun c hc ↦ Finset.sum_eq_zero fun p _ ↦ Fin.elim0 (hN0 c hc ▸ p.1),
      Fintype.sum_prod_type, Fintype.sum_eq_single μ₀ fun μ hμ ↦ absurd (hμ₀ μ) hμ]
    have hSD (z) : (D.blockedFusionFamily.fusionSynthesis a b *
        D.blockedFusionFamily.directSum a b Y) (finSumFinEquiv p₁, finSumFinEquiv q₁) ⟨c₀, μ₀, z⟩ =
        (mixedEndpointMPOFusionSynthesis (D.WF₀ a b c₀ μ₀) (D.WF₁ a b c₀ μ₀) * Y c₀)
          (finProdFinEquiv (finSumFinEquiv p₁, finSumFinEquiv q₁)) z := by
      rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single c₀ fun c hc ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          simp [CompleteZipperFusionFamily.directSum, Matrix.blockDiagonal'_apply_ne _ _ _ hc],
        Fintype.sum_prod_type, Fintype.sum_eq_single μ₀ fun μ hμ ↦ absurd (hμ₀ μ) hμ]
      simp only [CompleteZipperFusionFamily.directSum, Matrix.blockDiagonal'_apply_eq,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.mul_apply]; rfl
    simp_rw [hSD]; rw [Matrix.mul_apply]; rfl
  rw [Matrix.conjTranspose_apply, hcop_eval (fun c ↦ (X c)ᴴ), hcop_eval X]
  have hsand (Y : Matrix (Fin (D.χ₀ c₀ + D.χ₁ c₀)) (Fin (D.χ₀ c₀ + D.χ₁ c₀)) ℂ)
      (p₁ : Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a)) (q₁ : Fin (D.χ₀ b) ⊕ Fin (D.χ₁ b))
      (p₂ : Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a)) (q₂ : Fin (D.χ₀ b) ⊕ Fin (D.χ₁ b)) :
      (mixedEndpointMPOFusionSynthesis (D.WF₀ a b c₀ μ₀) (D.WF₁ a b c₀ μ₀) * Y *
        mixedEndpointMPOFusionAnalysis (D.VF₀ a b c₀ μ₀) (D.VF₁ a b c₀ μ₀))
        (finProdFinEquiv (finSumFinEquiv p₁, finSumFinEquiv q₁))
        (finProdFinEquiv (finSumFinEquiv p₂, finSumFinEquiv q₂)) =
      match p₁, q₁, p₂, q₂ with
      | .inl _, .inl _, .inl _, .inl _ =>
        Y (finSumFinEquiv (.inl (z0 c₀))) (finSumFinEquiv (.inl (z0 c₀)))
      | .inl _, .inl _, .inr _, .inr _ =>
        w₀ * v₁ * Y (finSumFinEquiv (.inl (z0 c₀))) (finSumFinEquiv (.inr (z1 c₀)))
      | .inr _, .inr _, .inl _, .inl _ =>
        w₁ * v₀ * Y (finSumFinEquiv (.inr (z1 c₀))) (finSumFinEquiv (.inl (z0 c₀)))
      | .inr _, .inr _, .inr _, .inr _ =>
        Y (finSumFinEquiv (.inr (z1 c₀))) (finSumFinEquiv (.inr (z1 c₀)))
      | _, _, _, _ => 0 := by
    have hY : Y = (Y.submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext _ _; simp
    rw [hY, mixedEndpointMPOFusion_sandwich]
    simp only [Matrix.submatrix_apply, show ∀ (u : Fin (D.χ₀ a) ⊕ Fin (D.χ₁ a))
      (v : Fin (D.χ₀ b) ⊕ Fin (D.χ₁ b)), (mixedEndpointActedEquiv _ _ _ _).symm
        (finProdFinEquiv (finSumFinEquiv u, finSumFinEquiv v)) = (u, v) from
      fun _ _ ↦ by simp [mixedEndpointActedEquiv], mixedEndpointFusion_sandwich_apply]
    rcases p₁ with p₁ | p₁ <;> rcases q₁ with q₁ | q₁ <;> rcases p₂ with p₂ | p₂ <;>
      rcases q₂ with q₂ | q₂ <;> try rfl
    all_goals
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hz0, hz1]
      try simp_rw [Fintype.sum_eq_single (z0 c₀) fun u h ↦ absurd (hz0 c₀ u) h]
      try simp_rw [Fintype.sum_eq_single (z1 c₀) fun u h ↦ absurd (hz1 c₀ u) h]
    · change w₀ * _ * v₀ = _; rw [mul_right_comm, mul_comm w₀ v₀, hv₀w₀, one_mul]
    · change w₀ * _ * v₁ = _; ring
    · change w₁ * _ * v₀ = _; ring
    · change w₁ * _ * v₁ = _; rw [mul_right_comm, mul_comm w₁ v₁, hv₁w₁, one_mul]
  rw [hsand (X c₀)ᴴ, hsand (X c₀)]
  rcases x with _ | _ <;> rcases y with _ | _ <;> rcases x' with _ | _ <;> rcases y' with _ | _ <;>
    simp only [Matrix.conjTranspose_apply, star_mul', star_zero, hratio, star_star]

/-- For bond-dimension-1 multi-block data with isometric action maps and permutation multiplicities,
the dual bond gauge can be chosen unitary (`(U a)ᴴ * U a = 1`).
Source: GLM23, Section 5 and Appendix B. -/
theorem exists_unitaryBondGauge_of_bondDim_one (hw1 : D.w = fun _ ↦ 1) (hχ₀ : ∀ a, D.χ₀ a = 1)
    (hχ₁ : ∀ a, D.χ₁ a = 1)
    (hIsoA₀ : ∀ a x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (hM_col : ∀ a y, ∑ x, D.M a x y = 1) (hM_row : ∀ a x, ∑ y, D.M a x y = 1) :
    ∃ U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ,
      (∀ a, (U a)ᴴ * U a = 1) ∧ (∀ a i k, physicalAdjointTensor (D.jointMPO a) (i, k) =
        U a * D.jointMPO (D.dual a) (i, k) * (U a)ᴴ) := by
  let z0 (c : Fin r) : Fin (D.χ₀ c) := ⟨0, hχ₀ c ▸ one_pos⟩
  let z1 (c : Fin r) : Fin (D.χ₁ c) := ⟨0, hχ₁ c ▸ one_pos⟩
  have hz0 (c : Fin r) (u : Fin (D.χ₀ c)) : u = z0 c := Fin.ext (by have := hχ₀ c; omega)
  have hz1 (c : Fin r) (u : Fin (D.χ₁ c)) : u = z1 c := Fin.ext (by have := hχ₁ c; omega)
  let lam (a : Fin r) : ℂ := let g := D.dualGauge a
    g.G₀ (z0 a) (z0 (D.dual a)) * (g.c⁻¹ * g.H₁ (z1 (D.dual a)) (z1 a))
  have hlam (a : Fin r) : star (lam a) * lam a = 1 := by
    let g := D.dualGauge a
    obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit; obtain ⟨y, hMy1, _⟩ := unique_of_sum_eq_one (hM_row a x₀)
    let μ₀ : Fin (D.M a x₀ y) := ⟨0, by omega⟩
    have hμ₀ (μ : Fin (D.M a x₀ y)) : μ = μ₀ := Fin.ext (by omega)
    have hentry (k : Fin (D₀ x₀)) (l : Fin (D₁ x₀)) (r' : Fin (D₀ y)) (s' : Fin (D₁ y)) :
        star (D.WA₀ a x₀ y μ₀ (finProdFinEquiv (z0 a, k)) r' *
            D.VA₁ a x₀ y μ₀ s' (finProdFinEquiv (z1 a, l))) =
          lam a * ∑ ν : Fin (D.M (D.dual a) y x₀),
            D.WA₀ (D.dual a) y x₀ ν (finProdFinEquiv (z0 (D.dual a), r')) k *
            D.VA₁ (D.dual a) y x₀ ν l (finProdFinEquiv (z1 (D.dual a), s')) := by
      have hAdj := physicalAdjointTensor_weightedJointMixedMPO_of_gauge D.toJointMixedFusionBase
        D.hw a g
      simp only [hw1, weightedJointMixedMPO_one] at hAdj
      have h := congrFun (congrFun (hAdj
        (Fintype.equivFin _ (.inr (.inl ⟨x₀, k, l⟩)))
        (Fintype.equivFin _ (.inr (.inl ⟨y, r', s'⟩))))
        (finSumFinEquiv (.inl (z0 a)))) (finSumFinEquiv (.inr (z1 a)))
      simp only [MPOTensor.physicalAdjointTensor_apply, jointMixedMPO_equivFin,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, jointMixedMPOLetter_cross01,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply] at h
      rw [Fintype.sum_eq_single μ₀ fun μ hμ ↦ absurd (hμ₀ μ) hμ] at h
      rw [h, mixedEndpointBondGauge, mixedEndpointBondGauge, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.of_apply]
      simp_rw [Fintype.sum_eq_single (z0 (D.dual a)) fun u hu ↦ absurd (hz0 _ u) hu,
        Fintype.sum_eq_single (z1 (D.dual a)) fun u hu ↦ absurd (hz1 _ u) hu]
      dsimp only [lam, g]; ring
    have hfrob {D' : Fin s → ℕ} {χ' : Fin r → ℕ}
        {V : ∀ b x y', Fin (D.M b x y') → Matrix (Fin (D' y')) (Fin (χ' b * D' x)) ℂ}
        {W : ∀ b x y', Fin (D.M b x y') → Matrix (Fin (χ' b * D' x)) (Fin (D' y')) ℂ}
        (hχ' : ∀ b, χ' b = 1) (hIso' : ∀ b x y' ν, V b x y' ν = (W b x y' ν)ᴴ)
        (hRet' : ∀ b x y' ν, V b x y' ν * W b x y' ν = 1) (b : Fin r) (x y' : Fin s)
        (ν : Fin (D.M b x y')) :
        (∑ k : Fin (D' x), ∑ r' : Fin (D' y'),
          star (W b x y' ν (finProdFinEquiv (⟨0, hχ' b ▸ one_pos⟩, k)) r') *
            W b x y' ν (finProdFinEquiv (⟨0, hχ' b ▸ one_pos⟩, k)) r') = (D' y' : ℂ) := by
      rw [Finset.sum_comm]; convert congrArg Matrix.trace (hRet' b x y' ν) using 1
      · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hIso', Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r' _ ↦ ?_; symm
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
          Fintype.sum_eq_single ⟨0, hχ' b ▸ one_pos⟩ fun u hu ↦
            absurd (Fin.ext (by have := hχ' b; omega)) hu]
      · simp [Matrix.trace]
    have hfrob₀ (b : Fin r) (x y' : Fin s) (ν : Fin (D.M b x y')) :=
      hfrob hχ₀ hIsoA₀ (fun b x y' ν ↦ (D.hA₀ b x).retract ⟨y', ν⟩) b x y' ν
    have hfrob₁ (b : Fin r) (x y' : Fin s) (ν : Fin (D.M b x y')) :
        (∑ l : Fin (D₁ x), ∑ s' : Fin (D₁ y'),
          star (D.VA₁ b x y' ν s' (finProdFinEquiv (z1 b, l))) *
            D.VA₁ b x y' ν s' (finProdFinEquiv (z1 b, l))) = (D₁ y' : ℂ) := by
      simpa only [hIsoA₁, Matrix.conjTranspose_apply, star_star, mul_comm] using
        hfrob hχ₁ hIsoA₁ (fun b x y' ν ↦ (D.hA₁ b x).retract ⟨y', ν⟩) b x y' ν
    let rhs (k : Fin (D₀ x₀)) (l : Fin (D₁ x₀)) (r' : Fin (D₀ y)) (s' : Fin (D₁ y)) : ℂ :=
      ∑ ν : Fin (D.M (D.dual a) y x₀),
        D.WA₀ (D.dual a) y x₀ ν (finProdFinEquiv (z0 (D.dual a), r')) k *
        D.VA₁ (D.dual a) y x₀ ν l (finProdFinEquiv (z1 (D.dual a), s'))
    have hsum_eq : (D₀ y : ℂ) * (D₁ y : ℂ) = (star (lam a) * lam a) *
        ∑ k, ∑ l, ∑ r', ∑ s', star (rhs k l r' s') * rhs k l r' s' := by
      have hL : (D₀ y : ℂ) * (D₁ y : ℂ) = ∑ k, ∑ l, ∑ r', ∑ s',
          star (lam a * rhs k l r' s') * (lam a * rhs k l r' s') := by
        rw [← hfrob₀ a x₀ y μ₀, ← hfrob₁ a x₀ y μ₀]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r' _ ↦
          Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← hentry k l r' s', star_star, star_mul']; ring
      rw [hL]; simp_rw [star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hMd_pos : 0 < D.M (D.dual a) y x₀ := by
      by_contra h0; have hz : D.M (D.dual a) y x₀ = 0 := Nat.eq_zero_of_not_pos h0
      have hzero : (D₀ y : ℂ) * (D₁ y : ℂ) = 0 := by
        rw [hsum_eq]; convert mul_zero (star (lam a) * lam a)
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [rhs, Finset.sum_eq_zero fun ν _ ↦ Fin.elim0 (hz ▸ ν)]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (D.hD₀ y).ne')
        (Nat.cast_ne_zero.mpr (D.hD₁ y).ne') hzero
    have hMd1 : D.M (D.dual a) y x₀ = 1 := le_antisymm (by
      rw [← hM_row (D.dual a) y]
      exact Finset.single_le_sum (f := fun x ↦ D.M (D.dual a) y x)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)) hMd_pos
    let ν₀ : Fin (D.M (D.dual a) y x₀) := ⟨0, hMd_pos⟩
    have hν₀ (ν : Fin (D.M (D.dual a) y x₀)) : ν = ν₀ := Fin.ext (by omega)
    have hR : (∑ k, ∑ l, ∑ r', ∑ s', star (rhs k l r' s') * rhs k l r' s') =
        (D₀ x₀ : ℂ) * (D₁ x₀ : ℂ) := by
      rw [← hfrob₀ (D.dual a) y x₀ ν₀, ← hfrob₁ (D.dual a) y x₀ ν₀]
      simp_rw [rhs, Fintype.sum_eq_single ν₀ fun ν hν ↦ absurd (hν₀ ν) hν, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (D₁ x₀)))
        (t := Finset.univ (α := Fin (D₀ y)))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdy := D.dim_eq_of_perm_bondDim_one hχ₀ hχ₁ hM_col hM_row a x₀ y (by omega)
    rw [hR, hdy.1, hdy.2] at hsum_eq
    exact mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (D.hD₀ x₀).ne')
      (Nat.cast_ne_zero.mpr (D.hD₁ x₀).ne')) (hsum_eq.symm.trans (one_mul _).symm)
  let U (a : Fin r) : Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ :=
    (Matrix.fromBlocks (lam a • (1 : Matrix (Fin 1) (Fin 1) ℂ).submatrix
        (finCongr (hχ₀ a)) (finCongr (hχ₀ (D.dual a)))) 0 0
      ((1 : Matrix (Fin 1) (Fin 1) ℂ).submatrix
        (finCongr (hχ₁ a)) (finCongr (hχ₁ (D.dual a))))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  refine ⟨U, fun a ↦ ?_, fun a i k ↦ ?_⟩
  · ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    simp only [U, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
    rcases x with x | x <;> rcases y with y | y
    · rw [hz0 _ x, hz0 _ y]; simpa using (mul_comm _ _).trans (hlam a)
    · simp
    · simp
    · rw [hz1 _ x, hz1 _ y]; simp
  · dsimp only [jointMPO]; simp only [hw1, weightedJointMixedMPO_one]
    have hAdj := physicalAdjointTensor_weightedJointMixedMPO_of_gauge D.toJointMixedFusionBase
      D.hw a (D.dualGauge a) i k
    simp only [hw1, weightedJointMixedMPO_one] at hAdj
    rw [hAdj]
    let g := D.dualGauge a
    have hg0h0 : g.G₀ (z0 a) (z0 (D.dual a)) * g.H₀ (z0 (D.dual a)) (z0 a) = 1 := by
      have h := congrFun (congrFun g.hGH₀ (z0 a)) (z0 a)
      rw [Matrix.mul_apply, Fintype.sum_eq_single (z0 (D.dual a)) fun u hu ↦ absurd (hz0 _ u) hu]
        at h; simpa using h
    have hg1h1 : g.G₁ (z1 a) (z1 (D.dual a)) * g.H₁ (z1 (D.dual a)) (z1 a) = 1 := by
      have h := congrFun (congrFun g.hGH₁ (z1 a)) (z1 a)
      rw [Matrix.mul_apply, Fintype.sum_eq_single (z1 (D.dual a)) fun u hu ↦ absurd (hz1 _ u) hu]
        at h; simpa using h
    have hlam_inv : (g.c * g.G₁ (z1 a) (z1 (D.dual a))) * g.H₀ (z0 (D.dual a)) (z0 a) =
        star (lam a) := by
      have h1 : lam a * (g.c * g.G₁ (z1 a) (z1 (D.dual a)) * g.H₀ (z0 (D.dual a)) (z0 a)) = 1 := by
        calc _ = (g.G₀ (z0 a) (z0 (D.dual a)) * g.H₀ (z0 (D.dual a)) (z0 a)) *
            (g.G₁ (z1 a) (z1 (D.dual a)) * g.H₁ (z1 (D.dual a)) (z1 a)) * (g.c⁻¹ * g.c) := by
              dsimp only [lam]; ring
          _ = 1 := by rw [hg0h0, hg1h1, inv_mul_cancel₀ g.hc, mul_one, mul_one]
      have h2 := congrArg (star (lam a) * ·) h1
      rwa [← mul_assoc, hlam a, one_mul, mul_one] at h2
    ext x y; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
    dsimp only [U, mixedEndpointBondGauge, jointMixedMPO]
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    set m := jointMixedMPOLetter (D.O₀ (D.dual a)) (D.O₁ (D.dual a)) (D.VA₀ (D.dual a))
      (D.VA₁ (D.dual a)) (D.WA₀ (D.dual a)) (D.WA₁ (D.dual a))
      ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)
      ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm k)
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.mul_apply, Fintype.sum_sum_type]
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [hz0 a, hz1 a, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply, smul_eq_mul,
        zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero, zero_add,
        Fin.eq_zero (finCongr _ _), ↓reduceIte, mul_one, one_mul, star_one]
    · simp_rw [Fintype.sum_eq_single (z0 (D.dual a)) fun u hu ↦ absurd (hz0 _ u) hu]
      calc g.G₀ (z0 a) (z0 (D.dual a)) * m (.inl (z0 (D.dual a))) (.inl (z0 (D.dual a))) *
            g.H₀ (z0 (D.dual a)) (z0 a)
          = (g.G₀ (z0 a) (z0 (D.dual a)) * g.H₀ (z0 (D.dual a)) (z0 a)) *
            m (.inl (z0 (D.dual a))) (.inl (z0 (D.dual a))) := by ring
        _ = (star (lam a) * lam a) * m (.inl (z0 (D.dual a))) (.inl (z0 (D.dual a))) := by
            rw [hg0h0, hlam a]
        _ = _ := by ring
    · simp_rw [Fintype.sum_eq_single (z0 (D.dual a)) fun u hu ↦ absurd (hz0 _ u) hu,
        Fintype.sum_eq_single (z1 (D.dual a)) fun u hu ↦ absurd (hz1 _ u) hu]
      dsimp only [lam]; ring
    · simp_rw [Fintype.sum_eq_single (z0 (D.dual a)) fun u hu ↦ absurd (hz0 _ u) hu,
        Fintype.sum_eq_single (z1 (D.dual a)) fun u hu ↦ absurd (hz1 _ u) hu]
      rw [← hlam_inv]; ring
    · simp_rw [Fintype.sum_eq_single (z1 (D.dual a)) fun u hu ↦ absurd (hz1 _ u) hu]
      calc g.c * g.G₁ (z1 a) (z1 (D.dual a)) * m (.inr (z1 (D.dual a))) (.inr (z1 (D.dual a))) *
            (g.c⁻¹ * g.H₁ (z1 (D.dual a)) (z1 a))
          = (g.c * g.c⁻¹) * (g.G₁ (z1 a) (z1 (D.dual a)) * g.H₁ (z1 (D.dual a)) (z1 a)) *
            m (.inr (z1 (D.dual a))) (.inr (z1 (D.dual a))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ g.hc, hg1h1, one_mul, one_mul]

private theorem cross_row_sum_bondDim_one {χA χB : ℕ} {DA DB : Fin s → ℕ} {M : Fin s → Fin s → ℕ}
    (hχA : χA = 1)
    (VA : ∀ x y, Fin (M x y) → Matrix (Fin (DA y)) (Fin (χA * DA x)) ℂ)
    (WA : ∀ x y, Fin (M x y) → Matrix (Fin (χA * DA x)) (Fin (DA y)) ℂ)
    (VB : ∀ x y, Fin (M x y) → Matrix (Fin (DB y)) (Fin (χB * DB x)) ℂ)
    (WB : ∀ x y, Fin (M x y) → Matrix (Fin (χB * DB x)) (Fin (DB y)) ℂ)
    (hIsoA : ∀ x y μ, VA x y μ = (WA x y μ)ᴴ) (hIsoB : ∀ x y μ, VB x y μ = (WB x y μ)ᴴ)
    (hRetA : ∀ x y μ, VA x y μ * WA x y μ = 1) (hRetB : ∀ x y μ, VB x y μ * WB x y μ = 1)
    (hOrthB : ∀ x y₁ y₂ (μ : Fin (M x y₁)) (ν : Fin (M x y₂)),
      (⟨y₁, μ⟩ : Σ y, Fin (M x y)) ≠ ⟨y₂, ν⟩ → VB x y₁ μ * WB x y₂ ν = 0)
    (hM_col : ∀ y, ∑ x, M x y = 1) (y y' : Fin s) (r : Fin (DA y)) (r' : Fin (DA y'))
    (s' : Fin (DB y)) (s'' : Fin (DB y')) (α β : Fin χA) :
    (∑ x : Fin s, ∑ k : Fin (DA x), ∑ l : Fin (DB x), ∑ γ : Fin χB,
      (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (α, k)) r *
        VB x y μ s' (finProdFinEquiv (γ, l))) *
      star (∑ ν : Fin (M x y'), WA x y' ν (finProdFinEquiv (β, k)) r' *
        VB x y' ν s'' (finProdFinEquiv (γ, l)))) =
    if (⟨y, r, s'⟩ : (z : Fin s) × Fin (DA z) × Fin (DB z)) = ⟨y', r', s''⟩ then 1 else 0 := by
  let zA : Fin χA := ⟨0, hχA ▸ one_pos⟩; have hzA (u : Fin χA) : u = zA := Fin.ext (by omega)
  have hWB (x y) (μ : Fin (M x y)) : WB x y μ = (VB x y μ)ᴴ := by
    rw [hIsoB, Matrix.conjTranspose_conjTranspose]
  rw [hzA α, hzA β]
  have hcross (x : Fin s) :
      (∑ k : Fin (DA x), ∑ l : Fin (DB x), ∑ γ : Fin χB,
        (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (zA, k)) r *
          VB x y μ s' (finProdFinEquiv (γ, l))) *
        star (∑ ν : Fin (M x y'), WA x y' ν (finProdFinEquiv (zA, k)) r' *
          VB x y' ν s'' (finProdFinEquiv (γ, l)))) =
      ∑ μ : Fin (M x y), ∑ ν : Fin (M x y'),
        (VA x y' ν * WA x y μ) r' r * (VB x y μ * WB x y' ν) s' s'' := by
    refine Eq.trans ?_ ((sum_star_sum_mul_sum
      (fun ν k ↦ WA x y' ν (finProdFinEquiv (zA, k)) r')
      (fun μ k ↦ WA x y μ (finProdFinEquiv (zA, k)) r)
      (fun ν j ↦ VB x y' ν s'' j) (fun μ j ↦ VB x y μ s' j)).trans ?_)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_finProdFinEquiv]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · refine Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦ ?_)
      rw [hWB]; refine congrArg (· * _) ?_
      rw [Matrix.mul_apply, sum_finProdFinEquiv]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Fintype.sum_eq_single zA fun u hu ↦ absurd (hzA u) hu, hIsoA]; rfl
  simp_rw [hcross]; by_cases hy : y = y'
  · subst hy
    have hterm (x : Fin s) (μ ν : Fin (M x y)) :
        (VA x y ν * WA x y μ) r' r * (VB x y μ * WB x y ν) s' s'' =
          if μ = ν then (if r' = r then 1 else 0) * (if s' = s'' then 1 else 0) else 0 := by
      by_cases hμν : μ = ν
      · subst hμν; rw [hRetA x y μ, hRetB x y μ]; simp [Matrix.one_apply]
      · rw [hOrthB x y y μ ν (by simpa using hμν)]; simp [hμν]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum,
      hM_col y, Nat.cast_one, one_mul]
    by_cases hr : r = r' <;> by_cases hs : s' = s'' <;> simp [hr, hs, eq_comm]
  · have h0 (x : Fin s) (μ : Fin (M x y)) (ν : Fin (M x y')) :
        (VB x y μ * WB x y' ν) s' s'' = 0 := by
      rw [hOrthB x y y' μ ν fun h ↦ hy (congrArg Sigma.fst h)]; rfl
    simp [h0, hy]

private theorem cross_col_sum_bondDim_one {χA χB : ℕ} {DA DB : Fin s → ℕ} {M : Fin s → Fin s → ℕ}
    (hχA : χA = 1) (hχB : χB = 1)
    (VA : ∀ x y, Fin (M x y) → Matrix (Fin (DA y)) (Fin (χA * DA x)) ℂ)
    (WA : ∀ x y, Fin (M x y) → Matrix (Fin (χA * DA x)) (Fin (DA y)) ℂ)
    (VB : ∀ x y, Fin (M x y) → Matrix (Fin (DB y)) (Fin (χB * DB x)) ℂ)
    (WB : ∀ x y, Fin (M x y) → Matrix (Fin (χB * DB x)) (Fin (DB y)) ℂ)
    (hIsoA : ∀ x y μ, VA x y μ = (WA x y μ)ᴴ) (hIsoB : ∀ x y μ, VB x y μ = (WB x y μ)ᴴ)
    (hWVA : ∀ x y μ, WA x y μ * VA x y μ = 1) (hWVB : ∀ x y μ, WB x y μ * VB x y μ = 1)
    (hM_col : ∀ y, ∑ x, M x y = 1) (hM_row : ∀ x, ∑ y, M x y = 1)
    (x x' : Fin s) (k : Fin (DA x)) (k' : Fin (DA x')) (l : Fin (DB x)) (l' : Fin (DB x'))
    (α β : Fin χB) :
    (∑ y : Fin s, ∑ r : Fin (DA y), ∑ s' : Fin (DB y), ∑ γ : Fin χA,
      star (∑ μ : Fin (M x y), WA x y μ (finProdFinEquiv (γ, k)) r *
        VB x y μ s' (finProdFinEquiv (α, l))) *
      (∑ ν : Fin (M x' y), WA x' y ν (finProdFinEquiv (γ, k')) r *
        VB x' y ν s' (finProdFinEquiv (β, l')))) =
    if (⟨x, k, l⟩ : (z : Fin s) × Fin (DA z) × Fin (DB z)) = ⟨x', k', l'⟩ then 1 else 0 := by
  let zA : Fin χA := ⟨0, hχA ▸ one_pos⟩; let zB : Fin χB := ⟨0, hχB ▸ one_pos⟩
  have hzA (u : Fin χA) : u = zA := Fin.ext (by omega)
  have hzB (u : Fin χB) : u = zB := Fin.ext (by omega)
  have hWB (x y) (μ : Fin (M x y)) : WB x y μ = (VB x y μ)ᴴ := by
    rw [hIsoB, Matrix.conjTranspose_conjTranspose]
  rw [hzB α, hzB β]; simp_rw [Fintype.sum_eq_single zA fun u hu ↦ absurd (hzA u) hu]
  by_cases hx : x = x'
  · subst hx; obtain ⟨y₀, hM1, hMy0⟩ := unique_of_sum_eq_one (hM_row x)
    let μ₀ : Fin (M x y₀) := ⟨0, by omega⟩
    have hμ₀ (μ : Fin (M x y₀)) : μ = μ₀ := Fin.ext (by omega)
    rw [Fintype.sum_eq_single y₀ fun y hy ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [Finset.sum_eq_zero fun μ _ ↦
        Fin.elim0 (hMy0 y hy ▸ μ)]]
    simp_rw [Fintype.sum_eq_single μ₀ fun μ hμ ↦ absurd (hμ₀ μ) hμ, star_mul']
    have hprod : (∑ r : Fin (DA y₀), ∑ s' : Fin (DB y₀),
        star (WA x y₀ μ₀ (finProdFinEquiv (zA, k)) r) *
          star (VB x y₀ μ₀ s' (finProdFinEquiv (zB, l))) *
        (WA x y₀ μ₀ (finProdFinEquiv (zA, k')) r *
          VB x y₀ μ₀ s' (finProdFinEquiv (zB, l')))) =
        (WA x y₀ μ₀ * VA x y₀ μ₀) (finProdFinEquiv (zA, k')) (finProdFinEquiv (zA, k)) *
        (WB x y₀ μ₀ * VB x y₀ μ₀) (finProdFinEquiv (zB, l)) (finProdFinEquiv (zB, l')) := by
      simp only [Matrix.mul_apply, hIsoA, hWB, Matrix.conjTranspose_apply,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hprod, hWVA x y₀ μ₀, hWVB x y₀ μ₀]
    by_cases hk : k = k' <;> by_cases hl : l = l' <;>
      simp [hk, hl, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, eq_comm]
  · simp only [Sigma.mk.injEq, hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases h0 : M x y = 0
    · simp [Finset.sum_eq_zero fun μ _ ↦ Fin.elim0 (h0 ▸ μ)]
    · have h0' : M x' y = 0 := by
        have := Finset.add_le_sum (f := fun z ↦ M z y) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ x) (Finset.mem_univ x') hx
        have := hM_col y; omega
      simp [Finset.sum_eq_zero fun ν _ ↦ Fin.elim0 (h0' ▸ ν)]

/-- A sum over the joint physical alphabet of a function supported on the sector of `p` is a sum
over that sector. -/
private theorem sum_eq_sum_sector {X : Type*} [AddCommMonoid X] {s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (p : JointMixedPhysical d₀ d₁ D₀ D₁) (F : JointMixedPhysical d₀ d₁ D₀ D₁ → X)
    (hF : ∀ k, jointSector k ≠ jointSector p → F k = 0) :
    ∑ k, F k = match p with
      | .inl _ => ∑ k, F (.inl k)
      | .inr (.inl _) => ∑ k, F (.inr (.inl k))
      | .inr (.inr (.inl _)) => ∑ k, F (.inr (.inr (.inl k)))
      | .inr (.inr (.inr _)) => ∑ k, F (.inr (.inr (.inr k))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases p with p | p | p | p
  · rw [Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inl k)) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inl k))) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inr k))) nofun, add_zero, add_zero, add_zero]
  · rw [Finset.sum_eq_zero fun k _ ↦ hF (.inl k) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inl k))) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inr k))) nofun, zero_add, add_zero, add_zero]
  · rw [Finset.sum_eq_zero fun k _ ↦ hF (.inl k) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inl k)) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inr k))) nofun, zero_add, zero_add, add_zero]
  · rw [Finset.sum_eq_zero fun k _ ↦ hF (.inl k) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inl k)) nofun,
      Finset.sum_eq_zero fun k _ ↦ hF (.inr (.inr (.inl k))) nofun, zero_add, zero_add, zero_add]

private theorem sum_fromBlocks {κ l m n o : Type*} [Fintype κ] (A : κ → Matrix n l ℂ)
    (B : κ → Matrix n m ℂ) (C : κ → Matrix o l ℂ) (E : κ → Matrix o m ℂ) :
    ∑ k, Matrix.fromBlocks (A k) (B k) (C k) (E k) =
      Matrix.fromBlocks (∑ k, A k) (∑ k, B k) (∑ k, C k) (∑ k, E k) := by
  ext (i | i) (j | j) <;> simp only [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private theorem submatrix_sum_finSumFinEquiv {κ : Type*} [Fintype κ] {m n : ℕ}
    (A : κ → Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) :
    ∑ k, (A k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (∑ k, A k).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

section SectorIsometry

variable {s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {m₀ m₁ : Type*} [Fintype m₀] [Fintype m₁]
  [DecidableEq m₀] [DecidableEq m₁]
  {L : JointMixedPhysical d₀ d₁ D₀ D₁ → JointMixedPhysical d₀ d₁ D₀ D₁ →
    Matrix (m₀ ⊕ m₁) (m₀ ⊕ m₁) ℂ}
  {T₀ : Fin d₀ → Fin d₀ → Matrix m₀ m₀ ℂ} {T₁ : Fin d₁ → Fin d₁ → Matrix m₁ m₁ ℂ}
  {X : (x : Fin s) × (Fin (D₀ x) × Fin (D₁ x)) → (x : Fin s) × (Fin (D₀ x) × Fin (D₁ x)) →
    Matrix m₀ m₁ ℂ}
  {Y : (x : Fin s) × (Fin (D₁ x) × Fin (D₀ x)) → (x : Fin s) × (Fin (D₁ x) × Fin (D₀ x)) →
    Matrix m₁ m₀ ℂ}

/-- A family of letters that preserves the sector and is row-orthonormal in each sector is
row-orthonormal, with the projector onto the left endpoint of the sector as its norm. -/
private theorem sum_mul_conjTranspose_of_sector
    (h : ∀ p q, jointSector p ≠ jointSector q → L p q = 0)
    (h₀ : ∀ i j, L (.inl i) (.inl j) = Matrix.fromBlocks (T₀ i j) 0 0 0)
    (h₁ : ∀ i j, L (.inr (.inr (.inr i))) (.inr (.inr (.inr j))) =
      Matrix.fromBlocks 0 0 0 (T₁ i j))
    (hX : ∀ i j, L (.inr (.inl i)) (.inr (.inl j)) = Matrix.fromBlocks 0 (X i j) 0 0)
    (hY : ∀ i j, L (.inr (.inr (.inl i))) (.inr (.inr (.inl j))) =
      Matrix.fromBlocks 0 0 (Y i j) 0)
    (hT₀ : ∀ i j, ∑ k, T₀ i k * (T₀ j k)ᴴ = if i = j then 1 else 0)
    (hT₁ : ∀ i j, ∑ k, T₁ i k * (T₁ j k)ᴴ = if i = j then 1 else 0)
    (hX' : ∀ i j, ∑ k, X i k * (X j k)ᴴ = if i = j then 1 else 0)
    (hY' : ∀ i j, ∑ k, Y i k * (Y j k)ᴴ = if i = j then 1 else 0)
    (p q : JointMixedPhysical d₀ d₁ D₀ D₁) :
    ∑ k, L p k * (L q k)ᴴ = if p = q then
      if jointPhysLeftSide p then Matrix.fromBlocks 0 0 0 1 else Matrix.fromBlocks 1 0 0 0
      else 0 := by
  by_cases hsec : jointSector p = jointSector q
  · refine (sum_eq_sum_sector p _ fun k hk ↦ by rw [h p k hk.symm, Matrix.zero_mul]).trans ?_
    rcases p with p | p | p | p <;> rcases q with q | q | q | q <;>
      cases hsec
    · simp only [h₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, sum_fromBlocks,
        Finset.sum_const_zero, hT₀, Sum.inl.injEq, jointPhysLeftSide]
      split_ifs <;> first | rfl | contradiction | exact Matrix.fromBlocks_zero
    · simp only [hX, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
        sum_fromBlocks, Finset.sum_const_zero, hX', Sum.inl.injEq, Sum.inr.injEq,
        jointPhysLeftSide]
      split_ifs <;> first | rfl | contradiction | exact Matrix.fromBlocks_zero
    · simp only [hY, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        sum_fromBlocks, Finset.sum_const_zero, hY', Sum.inl.injEq, Sum.inr.injEq,
        jointPhysLeftSide]
      split_ifs <;> first | rfl | exact Matrix.fromBlocks_zero
    · simp only [h₁, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, sum_fromBlocks,
        Finset.sum_const_zero, hT₁, Sum.inr.injEq, jointPhysLeftSide]
      split_ifs <;> first | rfl | exact Matrix.fromBlocks_zero
  · rw [ite_eq_right fun hpq ↦ hsec (congrArg jointSector hpq)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : jointSector p = jointSector k
    · rw [h q k fun hq ↦ hsec (hk.trans hq.symm), Matrix.conjTranspose_zero, Matrix.mul_zero]
    · rw [h p k hk, Matrix.zero_mul]

/-- The corresponding statement for columns, with the right endpoint of the sector. -/
private theorem sum_conjTranspose_mul_of_sector
    (h : ∀ p q, jointSector p ≠ jointSector q → L p q = 0)
    (h₀ : ∀ i j, L (.inl i) (.inl j) = Matrix.fromBlocks (T₀ i j) 0 0 0)
    (h₁ : ∀ i j, L (.inr (.inr (.inr i))) (.inr (.inr (.inr j))) =
      Matrix.fromBlocks 0 0 0 (T₁ i j))
    (hX : ∀ i j, L (.inr (.inl i)) (.inr (.inl j)) = Matrix.fromBlocks 0 (X i j) 0 0)
    (hY : ∀ i j, L (.inr (.inr (.inl i))) (.inr (.inr (.inl j))) =
      Matrix.fromBlocks 0 0 (Y i j) 0)
    (hT₀ : ∀ i j, ∑ k, (T₀ k i)ᴴ * T₀ k j = if i = j then 1 else 0)
    (hT₁ : ∀ i j, ∑ k, (T₁ k i)ᴴ * T₁ k j = if i = j then 1 else 0)
    (hX' : ∀ i j, ∑ k, (X k i)ᴴ * X k j = if i = j then 1 else 0)
    (hY' : ∀ i j, ∑ k, (Y k i)ᴴ * Y k j = if i = j then 1 else 0)
    (p q : JointMixedPhysical d₀ d₁ D₀ D₁) :
    ∑ k, (L k p)ᴴ * L k q = if p = q then
      if jointPhysRightSide p then Matrix.fromBlocks 0 0 0 1 else Matrix.fromBlocks 1 0 0 0
      else 0 := by
  by_cases hsec : jointSector p = jointSector q
  · refine (sum_eq_sum_sector p _ fun k hk ↦ by
      rw [h k p hk, Matrix.conjTranspose_zero, Matrix.zero_mul]).trans ?_
    rcases p with p | p | p | p <;> rcases q with q | q | q | q <;>
      cases hsec
    · simp only [h₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, sum_fromBlocks,
        Finset.sum_const_zero, hT₀, Sum.inl.injEq, jointPhysRightSide]
      split_ifs <;> first | rfl | contradiction | exact Matrix.fromBlocks_zero
    · simp only [hX, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        sum_fromBlocks, Finset.sum_const_zero, hX', Sum.inl.injEq, Sum.inr.injEq,
        jointPhysRightSide]
      split_ifs <;> first | rfl | exact Matrix.fromBlocks_zero
    · simp only [hY, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add,
        sum_fromBlocks, Finset.sum_const_zero, hY', Sum.inl.injEq, Sum.inr.injEq,
        jointPhysRightSide]
      split_ifs <;> first | rfl | contradiction | exact Matrix.fromBlocks_zero
    · simp only [h₁, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add, sum_fromBlocks,
        Finset.sum_const_zero, hT₁, Sum.inr.injEq, jointPhysRightSide]
      split_ifs <;> first | rfl | exact Matrix.fromBlocks_zero
  · rw [ite_eq_right fun hpq ↦ hsec (congrArg jointSector hpq)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : jointSector k = jointSector p
    · rw [h k q fun hq ↦ hsec (hk.symm.trans hq), Matrix.mul_zero]
    · rw [h k p hk, Matrix.conjTranspose_zero, Matrix.zero_mul]

end SectorIsometry

/-- One-site sector row and column isometry for `D.jointMPO` in the bond-dimension-1 permutation
regime. Source: GLM23, Section 5; Böhm--Nill--Szlachányi Def. 2.1. -/
theorem oneSiteIsometry_of_bondDim_one (hw1 : D.w = fun _ ↦ 1) (hχ₀ : ∀ a, D.χ₀ a = 1)
    (hχ₁ : ∀ a, D.χ₁ a = 1)
    (hO₀ : ∀ a i j, ∑ k, D.O₀ a (i, k) * (D.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁ : ∀ a i j, ∑ k, D.O₁ a (i, k) * (D.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hIsoA₀ : ∀ a x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (hM_col : ∀ a y, ∑ x, D.M a x y = 1) (hM_row : ∀ a x, ∑ y, D.M a x y = 1) :
    (∀ a i j, ∑ k, D.jointMPO a (i, k) * (D.jointMPO a (j, k))ᴴ =
      if i = j then mixedSectorProj D.χ₀ D.χ₁
        (jointPhysLeftSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0) ∧
    (∀ a i j, ∑ k, (D.jointMPO a (k, i))ᴴ * D.jointMPO a (k, j) =
      if i = j then mixedSectorProj D.χ₀ D.χ₁
        (jointPhysRightSide ((Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i)) a
      else 0) := by
  have hO₀_col (a) := oneSite_col_of_row_bondDim_one (hχ₀ a) (hO₀ a)
  have hO₁_col (a) := oneSite_col_of_row_bondDim_one (hχ₁ a) (hO₁ a)
  have hWV (a x y) (μ : Fin (D.M a x y)) :
      D.WA₀ a x y μ * D.VA₀ a x y μ = 1 ∧ D.WA₁ a x y μ * D.VA₁ a x y μ = 1 :=
    let hd := D.dim_eq_of_perm_bondDim_one hχ₀ hχ₁ hM_col hM_row a x y (Fin.pos μ)
    ⟨right_inv_of_dim_eq (by rw [hχ₀ a, one_mul, hd.1]) ((D.hA₀ a x).retract ⟨y, μ⟩),
     right_inv_of_dim_eq (by rw [hχ₁ a, one_mul, hd.2]) ((D.hA₁ a x).retract ⟨y, μ⟩)⟩
  have hone {κ : Type} {m : ℕ} (hm : m = 1) [DecidableEq κ] {A : Matrix (Fin m) (Fin m) ℂ} {i j : κ}
      (h : ∀ α, A α α = if i = j then 1 else 0) : A = if i = j then 1 else 0 := by
    ext α β
    obtain rfl : α = β := Fin.ext (by omega)
    rw [h]
    split_ifs
    · exact (Matrix.one_apply_eq α).symm
    · rfl
  constructor
  · intro a i j
    obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMPO, hw1, weightedJointMixedMPO_one, jointMixedMPO_equivFin,
      submatrix_mul_conjTranspose_submatrix, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    have h := sum_mul_conjTranspose_of_sector
      (fun _ _ ↦ jointMixedMPOLetter_eq_zero_of_sector_ne (D.O₀ a) (D.O₁ a) (D.VA₀ a) (D.VA₁ a)
        (D.WA₀ a) (D.WA₁ a))
      (jointMixedMPOLetter_left _ _ _ _ _ _) (jointMixedMPOLetter_right _ _ _ _ _ _)
      (jointMixedMPOLetter_cross01 _ _ _ _ _ _) (jointMixedMPOLetter_cross10 _ _ _ _ _ _)
      (hO₀ a) (hO₁ a)
      (fun u v ↦ hone (hχ₀ a) fun α ↦ by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_sigma, Fintype.sum_prod_type]
        exact cross_row_sum_bondDim_one (hχ₀ a) (D.VA₀ a) (D.WA₀ a) (D.VA₁ a) (D.WA₁ a)
            (hIsoA₀ a) (hIsoA₁ a) (fun x y μ ↦ (D.hA₀ a x).retract ⟨y, μ⟩)
            (fun x y μ ↦ (D.hA₁ a x).retract ⟨y, μ⟩)
            (fun x _ _ _ _ h ↦ (D.hA₁ a x).orthogonal _ _ h) (hM_col a) u.1 v.1 _ _ _ _ α α)
      (fun u v ↦ hone (hχ₁ a) fun α ↦ by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_sigma, Fintype.sum_prod_type]
        exact cross_row_sum_bondDim_one (hχ₁ a) (D.VA₁ a) (D.WA₁ a) (D.VA₀ a) (D.WA₀ a)
            (hIsoA₁ a) (hIsoA₀ a) (fun x y μ ↦ (D.hA₁ a x).retract ⟨y, μ⟩)
            (fun x y μ ↦ (D.hA₀ a x).retract ⟨y, μ⟩)
            (fun x _ _ _ _ h ↦ (D.hA₀ a x).orthogonal _ _ h) (hM_col a) u.1 v.1 _ _ _ _ α α) p q
    rw [submatrix_sum_finSumFinEquiv, h, mixedSectorProj]
    split_ifs <;> rfl
  · intro a i j
    obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective i
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective j
    rw [← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp]
    simp only [jointMPO, hw1, weightedJointMixedMPO_one, jointMixedMPO_equivFin,
      conjTranspose_submatrix_mul_submatrix, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    have h := sum_conjTranspose_mul_of_sector
      (fun _ _ ↦ jointMixedMPOLetter_eq_zero_of_sector_ne (D.O₀ a) (D.O₁ a) (D.VA₀ a) (D.VA₁ a)
        (D.WA₀ a) (D.WA₁ a))
      (jointMixedMPOLetter_left _ _ _ _ _ _) (jointMixedMPOLetter_right _ _ _ _ _ _)
      (jointMixedMPOLetter_cross01 _ _ _ _ _ _) (jointMixedMPOLetter_cross10 _ _ _ _ _ _)
      (hO₀_col a) (hO₁_col a)
      (fun u v ↦ hone (hχ₁ a) fun α ↦ by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_sigma, Fintype.sum_prod_type]
        exact cross_col_sum_bondDim_one (hχ₀ a) (hχ₁ a) (D.VA₀ a) (D.WA₀ a) (D.VA₁ a) (D.WA₁ a)
            (hIsoA₀ a) (hIsoA₁ a) (fun x y μ ↦ (hWV a x y μ).1) (fun x y μ ↦ (hWV a x y μ).2)
            (hM_col a) (hM_row a) u.1 v.1 _ _ _ _ α α)
      (fun u v ↦ hone (hχ₀ a) fun α ↦ by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fintype.sum_sigma, Fintype.sum_prod_type]
        exact cross_col_sum_bondDim_one (hχ₁ a) (hχ₀ a) (D.VA₁ a) (D.WA₁ a) (D.VA₀ a) (D.WA₀ a)
            (hIsoA₁ a) (hIsoA₀ a) (fun x y μ ↦ (hWV a x y μ).2) (fun x y μ ↦ (hWV a x y μ).1)
            (hM_col a) (hM_row a) u.1 v.1 _ _ _ _ α α) p q
    rw [submatrix_sum_finSumFinEquiv, h, mixedSectorProj]
    split_ifs <;> rfl

/-- **Unconditional multi-block invertible / finite-group BNS C\*-weak-Hopf realization:**
for arbitrary `s ≥ 1` blocks and bond-dimension-1 (`χ₀ = χ₁ = 1`) unitary endpoint MPOs with
isometric action maps (`VA = WAᴴ`) and permutation action multiplicities
(`∀ a y, ∑ x, M a x y = 1` and `∀ a x, ∑ y, M a x y = 1`), **all 15 Böhm--Nill--Szlachányi
C\*-weak-Hopf axioms hold unconditionally**.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5 and Appendix B. -/
theorem weakHopfAxioms_of_bondDim_one (hw1 : D.w = fun _ ↦ 1) (hχ₀ : ∀ a, D.χ₀ a = 1)
    (hχ₁ : ∀ a, D.χ₁ a = 1)
    (hO₀ : ∀ a i j, ∑ k, D.O₀ a (i, k) * (D.O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁ : ∀ a i j, ∑ k, D.O₁ a (i, k) * (D.O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hIsoA₀ : ∀ a x y μ, D.VA₀ a x y μ = (D.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, D.VA₁ a x y μ = (D.WA₁ a x y μ)ᴴ)
    (hM_col : ∀ a y, ∑ x, D.M a x y = 1) (hM_row : ∀ a x, ∑ y, D.M a x y = 1) :
    IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
      D.weakHopfRepresentation.integral := by
  have hComp (a b : Fin r) : (∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1) ∧
      (∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1) := by
    obtain ⟨c₀, hc₀1, hN0⟩ := unique_of_sum_eq_one (D.sum_N_eq_one_of_bondDim_one hχ₀ hO₀ a b)
    let μ₀ : Fin (D.N a b c₀) := ⟨0, by omega⟩
    have hcard {d' : ℕ} {χ' : Fin r → ℕ} {O' : ∀ c, MPOTensor d' (χ' c)}
        {V : ∀ c, Fin (D.N a b c) → Matrix (Fin (χ' c)) (Fin (χ' a * χ' b)) ℂ}
        {W : ∀ c, Fin (D.N a b c) → Matrix (Fin (χ' a * χ' b)) (Fin (χ' c)) ℂ}
        (hF : IsBiorthogonalDecomposition (mulTensor (O' a) (O' b))
          (fun q : Σ c, Fin (D.N a b c) ↦ O' q.1) (fun q ↦ V q.1 q.2) (fun q ↦ W q.1 q.2))
        (hχ' : ∀ c, χ' c = 1) : ∑ c, ∑ μ, W c μ * V c μ = 1 := by
      rw [Fintype.sum_eq_single c₀ fun c hc ↦ Finset.sum_eq_zero fun μ _ ↦
        Fin.elim0 (hN0 c hc ▸ μ), Fintype.sum_eq_single μ₀ fun μ hμ ↦
        absurd (Fin.ext (by omega)) hμ]
      exact right_inv_of_dim_eq (by rw [hχ' c₀, hχ' a, hχ' b, one_mul]) (hF.retract ⟨c₀, μ₀⟩)
    exact ⟨hcard (D.hF₀ a b) hχ₀, hcard (D.hF₁ a b) hχ₁⟩
  obtain ⟨U, hUnit, hAdjU⟩ :=
    D.exists_unitaryBondGauge_of_bondDim_one hw1 hχ₀ hχ₁ hIsoA₀ hIsoA₁ hM_col hM_row
  obtain ⟨hRow1, hCol1⟩ :=
    D.oneSiteIsometry_of_bondDim_one hw1 hχ₀ hχ₁ hO₀ hO₁ hIsoA₀ hIsoA₁ hM_col hM_row
  have hRow := isJointWordRowIsometry_blockOp_of_oneSite D.spanLength_pos
    (mixedSectorProj D.χ₀ D.χ₁) D.jointMPO
    (weightedJointMixedMPO_mul_mixedSectorProj D.toJointMixedFusionBase D.w) hRow1
  have hCol := isJointWordColIsometry_blockOp_of_oneSite D.spanLength_pos
    (mixedSectorProj D.χ₀ D.χ₁) D.jointMPO
    (mixedSectorProj_mul_weightedJointMixedMPO D.toJointMixedFusionBase D.w) hCol1
  have hU := D.pullThrough_and_integral_unconditional
  have hSI := D.pullThrough_star_involutive U hUnit hAdjU
  have hFS := D.first_second_antipode_iff_wordIsometry (fun a b ↦ (hComp a b).1)
    (fun a b ↦ (hComp a b).2)
  exact ⟨D.weakUnit_comul, D.weakCounit_mul_of_completeFusion (fun a b ↦ (hComp a b).1)
    (fun a b ↦ (hComp a b).2), D.comul_one_ne_tmul, D.cstar_positivity,
    D.pullThrough_mul_of_coproductStar
      (D.coproduct_conjTranspose_of_bondDim_one hχ₀ hχ₁ hO₀ hIsoA₀ hIsoA₁ hM_col hM_row),
    hU.2.2.1, hU.1, hU.2.1, hSI.1, hSI.2, hFS.1.2 hRow, hFS.2.2 hCol,
    D.thirdAntipode_of_isJointWordColIsometry hCol, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩

end JointMixedFusionData

end MPSTensor.MPOSymmetry
