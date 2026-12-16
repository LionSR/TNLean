/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockMixedCanonicalParentPath
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.BlockInjectivePhaseCapstone

/-!
# Unit-channel multiplicity, isometric parent ground spaces, and unitary dual-gauge reduction

Provides the three intermediate results supporting `MultiBlockUnconditionalPhaseClassification`:

1. `multiBlock_unit_mult_eq_one_and_offdiag_zero`: for a bond-dimension-1 unit MPO channel
   (`χ = 1`) admitting a diagonal action index `m_e x : Fin (M x x)` on every block `x`, the
   action multiplicities satisfy `M x x = 1` and `M x y = 0` for `y ≠ x`.
2. `isMultiBlockGroundSpace_parent_rotatePhysical_isometry`: isometric physical embedding `E`
   (`Eᴴ * E = 1`) preserves `IsMultiBlockGroundSpace` for the canonical two-site parent
   interaction of `toTensorFromBlocks 1 (rotatePhysical E (A ·))` under `WordTupleSpanTop A 1`.
3. `exists_dualBlockEndpointGaugeData_of_unitaryActionLMatrixGaugeEquiv`: extracts unitarily
   regauged exact action maps `(VA₁', WA₁')` matching `actionLMatrix WF₀ VA₀ WA₀` verbatim together
   with `DualBlockEndpointGaugeData` on every channel from `UnitaryActionLMatrixGaugeEquiv`,
   joint scalar physical Gram, proportional-to-adjoint action maps, and unit-channel cap data.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 517–605,
1240–1331, 1582–1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody ManyBody.Interaction MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder

namespace MPSTensor.MPOSymmetry

section DualGaugeReduction

/-- For a bond-dimension-`1` MPO channel (`χ = 1`) admitting at least one diagonal action channel
`m_e x : Fin (M x x)` on every block `x : Fin s` with positive bond dimensions `∀ x, 0 < D x`,
exact biorthogonal decomposition forces `M x x = 1` and `M x y = 0` for all `y ≠ x`. -/
theorem multiBlock_unit_mult_eq_one_and_offdiag_zero {d s χ : ℕ} {D : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {O : MPOTensor d χ} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ}
    {W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ}
    (hD : ∀ x, 0 < D x) (hχ : χ = 1) (m_e : ∀ x, Fin (M x x))
    (h : ∀ x, IsBiorthogonalDecomposition (actTensor O (A x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A q.1) (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2))
    (x : Fin s) : M x x = 1 ∧ ∀ y : Fin s, y ≠ x → M x y = 0 := by
  let f : (Fin (χ * D x) → ℂ) →ₗ[ℂ] ((q : (y : Fin s) × Fin (M x y)) → Fin (D q.1) → ℂ) :=
    { toFun := fun v q r ↦ (V x q.1 q.2 *ᵥ v) r
      map_add' := fun _ _ ↦ by ext q r; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext q r; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := fun w ↦
    ⟨∑ q : (y : Fin s) × Fin (M x y), W x q.1 q.2 *ᵥ w q, by
      ext ⟨y, μ⟩ r; change (V x y μ *ᵥ ∑ q, W x q.1 q.2 *ᵥ w q) r = w ⟨y, μ⟩ r
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single ⟨y, μ⟩ (fun q _ hq ↦ by
        rw [Matrix.mulVec_mulVec, (h x).orthogonal ⟨y, μ⟩ q hq.symm, Matrix.zero_mulVec]; rfl)
        (by simp), Matrix.mulVec_mulVec, (h x).retract ⟨y, μ⟩, Matrix.one_mulVec]⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin,
    Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [hχ, one_mul, ← Finset.add_sum_erase Finset.univ (fun y ↦ M x y * D y) (Finset.mem_univ x)]
    at hle
  have hMxx : M x x = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_right (by simpa [one_mul] using le_trans (Nat.le_add_right _ _) hle)
      (hD x)) (Nat.zero_lt_of_lt (m_e x).isLt)
  refine ⟨hMxx, fun y hyx ↦ ?_⟩
  rw [hMxx, one_mul] at hle
  have hsum0 : ∑ z ∈ Finset.univ.erase x, M x z * D z = 0 := by omega
  exact (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hsum0) y
    (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩))).resolve_right (hD y).ne'

/-- Under `0 < s`, positive bond dimensions `∀ x, 0 < D x`, simultaneous one-site spanning
`WordTupleSpanTop A 1`, and an isometric physical embedding `E` (`Eᴴ * E = 1`), the embedded
blocks `fun x ↦ rotatePhysical E (A x)` generate the exact multi-block ground space of their
canonical two-site parent interaction on every ring of length `N ≥ 2`. -/
theorem isMultiBlockGroundSpace_parent_rotatePhysical_isometry {s d₀ d : ℕ} {D : Fin s → ℕ}
    (hs : 0 < s) (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d₀ (D x)}
    (hSpan : WordTupleSpanTop A 1) {E : Matrix (Fin d) (Fin d₀) ℂ} (hIso : Eᴴ * E = 1) :
    IsMultiBlockGroundSpace
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical E (A x))) 2))
      (fun x ↦ rotatePhysical E (A x)) := by
  have hSpan' : WordTupleSpanTop (fun x ↦ rotatePhysical E (A x)) 1 := by
    unfold WordTupleSpanTop at hSpan ⊢
    rwa [span_wordTuple_rotatePhysical_eq_of_leftInverse E Eᴴ hIso A 1]
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  have hneD : Nonempty (Fin d) := by
    by_contra hEmp; rw [not_nonempty_iff] at hEmp
    let x₀ : Fin s := ⟨0, hs⟩
    have h1 : (1 : Matrix (Fin (D x₀)) (Fin (D x₀)) ℂ) ∈
        Submodule.span ℂ (Set.range (fun i : Fin d ↦ rotatePhysical E (A x₀) i)) :=
      (hSpan'.isInjective_one x₀) ▸ Submodule.mem_top
    rw [Set.range_eq_empty_iff.mpr hEmp, Submodule.span_empty, Submodule.mem_bot] at h1
    simpa using congrFun (congrFun h1 ⟨0, hD x₀⟩) ⟨0, hD x₀⟩
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (translationInvariant N (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks
      (μ := fun _ ↦ 1) (fun x ↦ rotatePhysical E (A x))) 2))).hamiltonian.PosSemidef :=
    posSemidef_hamiltonian_translationInvariant (posSemidef_toMatrix'_parentInteraction _ 2)
  have hker : LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
          (fun x ↦ rotatePhysical E (A x))) 2))).hamiltonian) =
      (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (A x)) N).range :=
    ker_hamiltonian_parentRingInteraction_toTensorFromBlocks_eq_range_blockPeriodicMpvMapES
      (fun _ ↦ 1) (fun x ↦ rotatePhysical E (A x)) (fun _ ↦ one_ne_zero) one_pos hSpan' le_rfl hN
  have hinj : Function.Injective (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (A x)) N) :=
    blockPeriodicMpvMapES_injective_of_wordTupleSpanTop _
      (wordTupleSpanTop_of_ge_of_pos _ hSpan' one_pos (by omega))
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (translationInvariant N (LinearMap.toMatrix' (parentInteraction
      (toTensorFromBlocks (μ := fun _ ↦ 1) (fun x ↦ rotatePhysical E (A x))) 2))).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    let e₀ : EuclideanSpace ℂ (Fin s) := EuclideanSpace.single ⟨0, hs⟩ 1
    have he₀ : e₀ ≠ 0 := fun hz ↦ by
      have h1 := congrFun (congrArg WithLp.ofLp hz) ⟨0, hs⟩; simp [e₀] at h1
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (A x)) N e₀) ⟨?_, fun hz ↦ he₀
        (hinj (hz.trans (map_zero _).symm))⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact LinearMap.mem_ker.mp (hker.symm ▸ ⟨e₀, rfl⟩)
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
      (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [ManyBody.groundSpace_zero]; exact hker

/-- On a self-dual unit channel of bond dimension one, a unit synthesis map whose analysis map
is `ρ'` times its adjoint has diagonal slice-adjoint coupling `ρ' * H'` at the unit coordinate. -/
private theorem blockSliceAdjointM_unit_eq {r s : ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {dual : Fin r → Fin r} {e : Fin r} (hde : dual e = e) (x : Fin s) (m : Fin (M e x x))
    {χ' : Fin r → ℕ} {D' : Fin s → ℕ} (hD' : 0 < D' x) (he' : χ' e = 1) (u' : Fin (χ' e))
    (H' : Matrix (Fin (χ' (dual e))) (Fin (χ' e)) ℂ)
    (VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D' y)) (Fin (χ' a * D' x)) ℂ)
    (WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ' a * D' x)) (Fin (D' y)) ℂ) (ρ' : ℂ)
    (hIsoE : ∀ r' β l, VA' e x x m r' (finProdFinEquiv (β, l)) =
      ρ' * star (WA' e x x m (finProdFinEquiv (β, l)) r'))
    (hUnitE : ∀ (u : Fin (χ' e)) (k r' : Fin (D' x)),
      WA' e x x m (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0) :
    blockSliceAdjointM H' (WA' e) (VA' (dual e)) x x m (hde.symm ▸ m) =
      ρ' * H' (hde.symm ▸ u') u' := by
  have hD'ne : (D' x : ℂ) ≠ 0 := by exact_mod_cast hD'.ne'
  rw [blockSliceAdjointM, Finset.sum_eq_single u' (fun v _ hv ↦ (hv (Fin.ext (by omega))).elim)
    (by simp), Finset.sum_eq_single (hde.symm ▸ u') (fun v _ hv ↦ (hv (Fin.ext (by
      have hch : χ' (dual e) = 1 := by rw [hde]; exact he'
      have h1 := v.isLt; have h2 := (hde.symm ▸ u').isLt; omega))).elim) (by simp)]
  have hVA_eq : ∀ l v, VA' (dual e) x x (hde.symm ▸ m) l
      (finProdFinEquiv (hde.symm ▸ u', v)) = if v = l then ρ' else 0 := fun l v ↦ by
    have aux : ∀ {c : Fin r} (hc : c = e),
        VA' c x x (hc.symm ▸ m) l (finProdFinEquiv (hc.symm ▸ u', v)) =
          VA' e x x m l (finProdFinEquiv (u', v)) := by rintro _ rfl; rfl
    rw [aux hde, hIsoE l u' v, hUnitE u' v l]; split_ifs <;> simp
  have hinner : ∑ l : Fin (D' x), ∑ v : Fin (D' x),
        VA' (dual e) x x (hde.symm ▸ m) l (finProdFinEquiv (hde.symm ▸ u', v)) *
          H' (hde.symm ▸ u') u' * star (WA' e x x m (finProdFinEquiv (u', l)) v) =
      (D' x : ℂ) * (ρ' * H' (hde.symm ▸ u') u') := by
    simp_rw [hVA_eq, hUnitE u']
    have hsum_l : ∀ l : Fin (D' x), ∑ v : Fin (D' x), (if v = l then ρ' else 0) *
        H' (hde.symm ▸ u') u' * star (if l = v then (1 : ℂ) else 0) =
        ρ' * H' (hde.symm ▸ u') u' := fun l ↦ by
      rw [Finset.sum_eq_single l (fun v _ hvl ↦ by simp [hvl]) (by simp)]; simp
    simp_rw [hsum_l]; simp
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ hD'ne, one_mul]

/-- Scaling the unit-channel analysis maps by `u` and the unit-channel synthesis map by
`star u`, with `u * star u = 1`, multiplies the unit-channel `L`-matrix entry by `u`. -/
private theorem actionLMatrix_unit_smul {r s : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    {dual : Fin r → Fin r} {e : Fin r} (hde : dual e = e) (x : Fin s) (m : Fin (M e x x))
    (k : Fin (Nf e (dual e) e)) (u : ℂ) (hu : u * star u = 1)
    (hV : VA' e x x m = u • VA e x x m) (hW : WA' e x x m = star u • WA e x x m) :
    actionLMatrix WF VA' WA' e (dual e) x x ⟨x, m, hde.symm ▸ m⟩ ⟨e, m, k⟩ =
      u * actionLMatrix WF VA WA e (dual e) x x ⟨x, m, hde.symm ▸ m⟩ ⟨e, m, k⟩ := by
  have hVA_de : VA' (dual e) x x (hde.symm ▸ m) = u • VA (dual e) x x (hde.symm ▸ m) := by
    have aux : ∀ {c : Fin r} (hc : c = e),
        VA' c x x (hc.symm ▸ m) = u • VA c x x (hc.symm ▸ m) := by
      rintro _ rfl; exact hV
    exact aux hde
  have hid_smul : ∀ (c : ℂ) (B : Matrix (Fin (D x)) (Fin (χ (dual e) * D x)) ℂ),
      idKron (χ e) (c • B) = c • idKron (χ e) B := fun c B ↦ by
    ext p q; simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  let Assoc := mulTensorAssocInvMatrix (χ e) (χ (dual e)) (D x)
  let K := kronId (WF e (dual e) e k) (D x)
  change (D x : ℂ)⁻¹ * Matrix.trace (((VA' e x x m *
      idKron (χ e) (VA' (dual e) x x (hde.symm ▸ m))) * Assoc) * (K * WA' e x x m)) =
    u * ((D x : ℂ)⁻¹ * Matrix.trace (((VA e x x m *
      idKron (χ e) (VA (dual e) x x (hde.symm ▸ m))) * Assoc) * (K * WA e x x m)))
  rw [hV, hVA_de, hid_smul, hW, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc _ = (u * (u * star u)) * ((D x : ℂ)⁻¹ * Matrix.trace
        (((VA e x x m * idKron (χ e) (VA (dual e) x x (hde.symm ▸ m))) * Assoc) *
          (K * WA e x x m))) := by ring
    _ = _ := by rw [hu, mul_one]

/-- **Unitary dual-gauge reduction for multi-block endpoints:** given
`UnitaryActionLMatrixGaugeEquiv`, joint scalar physical Gram, dimension-preserving non-empty
transitions, proportional-to-adjoint action maps, and unit-channel fusion-cap compatibility
(`dual e = e`, `χ e = 1`), extracts unitarily regauged exact action maps `(VA₁', WA₁')` with
equal raw `actionLMatrix` and `DualBlockEndpointGaugeData` on every channel `a : Fin r`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 517–605, 1240–1331, 1690–1777). -/
theorem exists_dualBlockEndpointGaugeData_of_unitaryActionLMatrixGaugeEquiv
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hs : 0 < s)
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (jointPhysicalMatrix A₀)ᴴ * jointPhysicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (jointPhysicalMatrix A₁)ᴴ * jointPhysicalMatrix A₁ = lam₁ • 1)
    {dual : Fin r → Fin r} {e : Fin r} (hde : dual e = e) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : ∀ x, Fin (M e x x)) (k_e : ∀ a, Fin (Nf a (dual a) e))
    {G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ}
    {H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ}
    {G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ}
    {H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ}
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
    (hDimEq₀ : ∀ a x y, 0 < M a x y → D₀ y = D₀ x) (hDimEq₁ : ∀ a x y, 0 < M a x y → D₁ y = D₁ x)
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ} (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (hIso₀ : ∀ a y x μ r' β l, VA₀ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₀ a * star (WA₀ a y x μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a y x μ r' β l, VA₁ a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (WA₁ a y x μ (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ x (u : Fin (χ₀ e)) k r',
      WA₀ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ x (u : Fin (χ₁ e)) k r',
      WA₁ e x x (m_e x) (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
      WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
      WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)
    (hEq : UnitaryActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2)) ∧
      (∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁' WA₁' a b x y) ∧
      Nonempty (∀ a : Fin r, DualBlockEndpointGaugeData (fun _ ↦ 1) (O₀ a) (O₀ (dual a)) (O₁ a)
        (O₁ (dual a)) (VA₀ a) (VA₀ (dual a)) (VA₁' a) (VA₁' (dual a))
        (WA₀ a) (WA₀ (dual a)) (WA₁' a) (WA₁' (dual a))) := by
  classical
  obtain ⟨U, hU⟩ := hEq
  let Gg : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦ unitaryToGL (U a x y)
  let VA₁' := blockMultGaugeAnalysis Gg VA₁
  let WA₁' := blockMultGaugeSynthesis Gg WA₁
  have hA₁' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₁ Gg a x
  have hIso₁' : ∀ a y x μ r' β l, VA₁' a y x μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (WA₁' a y x μ (finProdFinEquiv (β, l)) r') := fun a y x μ r' β l ↦ by
    simp only [VA₁', WA₁', blockMultGaugeAnalysis, blockMultGaugeSynthesis, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [hIso₁ a y x ν r' β l, unitaryToGL_val, unitaryToGL_inv_val,
        Matrix.conjTranspose_apply, star_star]; ring
  have hL' : ∀ a b x y,
      actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁' WA₁' a b x y := fun a b x y ↦ by
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c x y z i j k μ).trans (Eq.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply])
      (actionLMatrix_actionRegauge WF₁ VA₁ WA₁ Gg a b c x y z i j k μ).symm)
  refine ⟨VA₁', WA₁', hA₁', hL', ⟨fun a ↦ ?_⟩⟩
  have hme : ∀ x, M e x x = 1 ∧ ∀ y, y ≠ x → M e x y = 0 :=
    fun x ↦ multiBlock_unit_mult_eq_one_and_offdiag_zero hD₁ he₁ m_e (hA₁ e) x
  have huniq_e : ∀ x (ν : Fin (M e x x)), ν = m_e x :=
    fun x ν ↦ Fin.ext (by have := (hme x).1; omega)
  let ue_fn : Fin s → ℂ :=
    fun x ↦ (U e x x : Matrix (Fin (M e x x)) (Fin (M e x x)) ℂ) (m_e x) (m_e x)
  have hue_mul : ∀ x, ue_fn x * star (ue_fn x) = 1 := fun x ↦ by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U e x x).property) (m_e x))
      (m_e x)
    rw [Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single (m_e x) (fun ν _ hν ↦ (hν (huniq_e x ν)).elim) (by simp)] at h1
    simpa [ue_fn, Matrix.conjTranspose_apply] using h1
  have hVA₁'_e : ∀ x, VA₁' e x x (m_e x) = ue_fn x • VA₁ e x x (m_e x) := fun x ↦ by
    ext r' p; simp only [VA₁', blockMultGaugeAnalysis, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (m_e x) (fun ν _ hν ↦ (hν (huniq_e x ν)).elim) (by simp),
      unitaryToGL_val]
  have hWA₁'_e : ∀ x, WA₁' e x x (m_e x) = star (ue_fn x) • WA₁ e x x (m_e x) := fun x ↦ by
    ext p r'; simp only [WA₁', blockMultGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (m_e x) (fun ν _ hν ↦ (hν (huniq_e x ν)).elim) (by simp),
      unitaryToGL_inv_val, Matrix.conjTranspose_apply]
  let x₀ : Fin s := ⟨0, hs⟩; let ue : ℂ := ue_fn x₀
  have hue_const : ∀ x : Fin s, ue_fn x = ue := by
    let u₀ : Fin (χ₀ e) := ⟨0, by omega⟩; let u₁ : Fin (χ₁ e) := ⟨0, by omega⟩
    have hHe1_ne : H₁ e (hde.symm ▸ u₁) u₁ ≠ 0 := by
      have h1 := congrFun (congrFun (hGH₁ e) u₁) u₁
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single (hde.symm ▸ u₁)
        (fun v _ hv ↦ (hv (Fin.ext (by
          have : χ₁ (dual e) = 1 := by rw [hde]; exact he₁
          have h1v := v.isLt; have h2v := (hde.symm ▸ u₁).isLt; omega))).elim) (by simp)] at h1
      intro hz; rw [hz, mul_zero] at h1; exact zero_ne_one h1
    have hval : ∀ x : Fin s, ue_fn x * ((ρ₁ e * κ₁ e) * (ρ₁ e * H₁ e (hde.symm ▸ u₁) u₁)) =
          (ρ₀ e * κ₀ e) * (ρ₀ e * H₀ e (hde.symm ▸ u₀) u₀) := fun x ↦ by
      have hEqx := (congrFun (congrFun (hL' e (dual e) x x) ⟨x, m_e x, hde.symm ▸ m_e x⟩)
        ⟨e, m_e x, k_e e⟩).symm
      have h0x := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₀ VA₀ WA₀ e (dual e) e he₀
        x x (m_e x) (k_e e) (hIso₀ e x x) (hUnit₀ x) (hCap₀ e) (m_e x) (hde.symm ▸ m_e x)
      rw [blockSliceAdjointM_unit_eq hde x (m_e x) (hD₀ x) he₀ u₀ (H₀ e) VA₀ WA₀ (ρ₀ e)
        (hIso₀ e x x (m_e x)) (hUnit₀ x)] at h0x
      have h1x := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁ WA₁ e (dual e) e he₁
        x x (m_e x) (k_e e) (hIso₁ e x x) (hUnit₁ x) (hCap₁ e) (m_e x) (hde.symm ▸ m_e x)
      rw [blockSliceAdjointM_unit_eq hde x (m_e x) (hD₁ x) he₁ u₁ (H₁ e) VA₁ WA₁ (ρ₁ e)
        (hIso₁ e x x (m_e x)) (hUnit₁ x)] at h1x
      rw [actionLMatrix_unit_smul WF₁ VA₁ VA₁' WA₁ WA₁' hde x (m_e x) (k_e e) (ue_fn x)
        (hue_mul x) (hVA₁'_e x) (hWA₁'_e x), h1x, h0x] at hEqx; exact hEqx
    have hden_ne : (ρ₁ e * κ₁ e) * (ρ₁ e * H₁ e (hde.symm ▸ u₁) u₁) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hρ₁ e) (hκ₁ e)) (mul_ne_zero (hρ₁ e) hHe1_ne)
    exact fun x ↦ mul_right_cancel₀ hden_ne ((hval x).trans (hval x₀).symm)
  have hcoeff_ne : star ue * (ρ₁ a * κ₁ a) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_mul_eq_one (hue_mul x₀)))
      (mul_ne_zero (hρ₁ a) (hκ₁ a))
  have hc_ne : (star ue * (ρ₁ a * κ₁ a))⁻¹ * (ρ₀ a * κ₀ a) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hcoeff_ne) (mul_ne_zero (hρ₀ a) (hκ₀ a))
  refine dualBlockEndpointGaugeData_of_jointScalarGram_of_smul hD₀ hD₁ hlam₀ hlam₁
    hGram₀ hGram₁ (hA₀ a) (hA₀ (dual a)) (hA₁' a) (hA₁' (dual a))
    (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
    (fun y x hm ↦ hDimEq₀ (dual a) x y hm) (fun y x hm ↦ hDimEq₁ (dual a) x y hm) hc_ne
    fun y x ↦ ?_
  ext μ ν
  have hL0 := blockActionLMatrix_eq_smul_blockSliceAdjointM WF₀ VA₀ WA₀ a (dual a) e he₀ x y
    (m_e x) (k_e a) (hIso₀ a y x) (hUnit₀ x) (hCap₀ a) μ ν
  let WA₁t : ∀ c x' y', Fin (M c x' y') → Matrix (Fin (χ₁ c * D₁ x')) (Fin (D₁ y')) ℂ :=
    fun c ↦ if h : c = e then h ▸ WA₁ e else WA₁' c
  have hL1_scale : actionLMatrix WF₁ VA₁' WA₁' a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ =
      star ue * actionLMatrix WF₁ VA₁' WA₁t a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ := by
    let S := sequentialActionAnalysis VA₁' a (dual a) x ⟨⟨y, ν⟩, x, μ⟩
    let K := kronId (WF₁ a (dual a) e (k_e a)) (D₁ x)
    change (D₁ x : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁' e x x (m_e x))) =
      star ue * ((D₁ x : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁t e x x (m_e x))))
    rw [hWA₁'_e x, hue_const x, show WA₁t e x x (m_e x) = WA₁ e x x (m_e x) by simp [WA₁t],
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  have hL1_eval : actionLMatrix WF₁ VA₁' WA₁' a (dual a) x x ⟨y, μ, ν⟩ ⟨e, m_e x, k_e a⟩ =
      (star ue * (ρ₁ a * κ₁ a)) * blockSliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) y x μ ν := by
    rw [hL1_scale]; by_cases hae : a = e
    · subst hae; by_cases hyx : y = x
      · subst hyx
        have hVA_e : ∀ μ' r' β l, VA₁' a y y μ' r' (finProdFinEquiv (β, l)) =
            (ue * ρ₁ a) * star (WA₁t a y y μ' (finProdFinEquiv (β, l)) r') := fun μ' r' β l ↦ by
          rw [huniq_e y μ', hIso₁' a y y (m_e y) r' β l, hWA₁'_e y, hue_const y]
          simp only [WA₁t, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]; ring
        have hM_e : blockSliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) y y μ ν =
            ue * blockSliceAdjointM (H₁ a) (WA₁t a) (VA₁' (dual a)) y y μ ν := by
          rw [huniq_e y μ]; simp only [blockSliceAdjointM, WA₁t, ↓reduceDIte, hWA₁'_e y,
            hue_const y, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
          rw [mul_left_comm]; congr 1; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁' WA₁t a (dual a) a he₁ y y
          (m_e y) (k_e a) hVA_e (by simpa [WA₁t] using hUnit₁ y) (hCap₁ a) μ ν, hM_e]; ring
      · have hlt : (μ : ℕ) < M a y x := μ.isLt
        have h0 : M a y x = 0 := (hme y).2 x (Ne.symm hyx); omega
    · rw [blockActionLMatrix_eq_smul_blockSliceAdjointM WF₁ VA₁' WA₁t a (dual a) e he₁ x y
        (m_e x) (k_e a) (by simpa [WA₁t, hae] using hIso₁' a y x)
        (by simpa [WA₁t] using hUnit₁ x) (hCap₁ a) μ ν,
        show WA₁t a = WA₁' a by simp [WA₁t, hae]]; ring
  have hEq := (congrFun (congrFun (hL' a (dual a) x x) ⟨y, μ, ν⟩) ⟨e, m_e x, k_e a⟩).symm
  rw [hL1_eval, hL0] at hEq
  have hmul := congrArg (fun z ↦ (star ue * (ρ₁ a * κ₁ a))⁻¹ * z) hEq
  rw [← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul] at hmul
  rw [hmul, Matrix.smul_apply, smul_eq_mul]; ring

end DualGaugeReduction

end MPSTensor.MPOSymmetry
