/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Chain
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
public import TNLean.MPS.MPU.Simple.TruncatedSymmetryGrowth
public import TNLean.MPS.MPU.Simple.SourceFactorsPhysicalAdjoint
public import TNLean.MPS.MPU.Representation.GroupIndex
public import TNLean.MPS.Tensor.BondReindex
import TNLean.MPS.MPU.Simple.SourcePeriodicSewing
import TNLean.MPS.MPU.Simple.VirtualSandwichBlocking
import TNLean.MPS.MPU.StandardForm.VirtualSourceFactorTransport
import TNLean.MPS.MPU.Index.CompositionIndex
import TNLean.MPS.MPU.Index.RepresentativeIndexTensorProduct
import TNLean.MPS.MPU.Representation.DaggerInverseGauge
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Word.OrderedProduct
import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork

/-!
# Physical-space truncated symmetries, interior action, and complementary relation

Resolves `docs/paper-gaps/fbc25_truncated_symmetry_endpoint_unitarity_scope.tex` for
arXiv:2502.20257 (`eq:truncsym`, 2062--2099; `eq:complementary`, 2176--2181; line 1547):
zero-index/finite-order rank identification $r[\mathcal U]=\ell[\mathcal U]=d$, physical-space
unitarity, the shared-endpoint complementary relation
(`docs/paper-gaps/fbc25_complementary_truncation_shared_endpoints.tex`), and interior action.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor
variable {d D : ℕ} {U : MPOTensor d D} {ρ : Matrix (Fin D) (Fin D) ℂ}

private lemma reindex_mul {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ e₁ e₂ e₃ A B

/-- A configuration of `n + 1` sites as its first label and the remaining ones. -/
def consEquiv (d n : ℕ) : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
  ⟨fun x ↦ Fin.cons x.1 x.2, fun f ↦ (f 0, Fin.tail f),
    by rintro ⟨_, _⟩; simp, Fin.cons_self_tail⟩

/-- A configuration of `n + 1` sites as the first `n` labels and the last one. -/
def snocEquiv (d n : ℕ) : ((Fin n → Fin d) × Fin d) ≃ (Fin (n + 1) → Fin d) :=
  ⟨fun x ↦ Fin.snoc x.1 x.2, fun f ↦ (Fin.init f, f (Fin.last n)),
    by rintro ⟨_, _⟩; simp, Fin.snoc_init_self⟩

private lemma sum_mul_three {a b : Type*} (f : Matrix a (Fin D) ℂ)
    (R : Matrix (Fin D) (Fin D) ℂ) (g : Matrix (Fin D) b ℂ) (i : a) (j : b) :
    (∑ α, ∑ β, f i α * R α β * g β j) = (f * R * g) i j := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-! ### Endpoint rank identification from zero index and finite order -/

/-- Zero-index simple canonical-form-II MPUs satisfy $r[\mathcal U]=d$ and $\ell[\mathcal U]=d$.
Source: arXiv:2502.20257, line 1547. -/
lemma IsMPUCanonicalFormII.sourceRanks_eq_physDim_of_index_eq_zero
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (hidx : hU.index = 0) :
    r[U] = d ∧ ℓ[U] = d := by
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr hU.nonempty_phys
  have hprod : r[U] * ℓ[U] = d ^ 2 := by
    have h := (hU.isMPUSimple_tfae.out 1 2).mp hsimple
    simpa only [Fintype.card_fin, pow_two] using h
  have hr : 0 < r[U] := Nat.pos_of_mul_pos_right (hprod ▸ Nat.pow_pos hd)
  have hℓ : 0 < ℓ[U] := Nat.pos_of_mul_pos_left (hprod ▸ Nat.pow_pos hd)
  refine sourceRanks_eq_physDim_of_sourceIndexValue_eq_zero U hr hℓ hd hprod ?_
  have hlog := hU.index_eq_logb_of_isMPUSimple_blockOp (k := 1) (by omega)
    (by rw [blockOp_one_eq_reindexPhysical]
        exact hsimple.reindexPhysical (Equiv.funUnique (Fin 1) (Fin d)))
  rw [blockOp_one_eq_reindexPhysical, rightRank_reindexPhysical,
    leftRank_reindexPhysical] at hlog
  change (1 / 2 : ℝ) * (Real.logb 2 r[U] - Real.logb 2 ℓ[U]) = 0; rw [← hlog, hidx]

private lemma exists_pow_mpo_index (hU : IsMPUCanonicalFormII U) :
    ∀ k : ℕ, ∃ (Dk : ℕ) (_ : NeZero Dk) (Uk : MPOTensor d Dk) (hUk : IsMPU Uk),
      (∀ N : ℕ, 0 < N → mpo Uk N = (mpo U N) ^ k) ∧
      (letI : NeZero d := hU.neZero_phys; hUk.index = (k : ℝ) * hU.index) := by
  let : NeZero d := hU.neZero_phys; let : NeZero D := hU.neZero_bond
  have hIdxEq := hU.isMPU.index_eq_canonical_representative hU (fun _ _ ↦ rfl)
  intro k; induction k with
  | zero =>
    exact ⟨1, inferInstance, identityMPUTensor d, identityMPUTensor_isMPU d,
      fun N _ ↦ by rw [mpo_identityMPUTensor, pow_zero],
      by simpa only [Nat.cast_zero, zero_mul] using IsMPU.index_identityMPUTensor d⟩
  | succ k ih =>
    obtain ⟨Dk, hDk, Uk, hUk, hmpo, hidx⟩ := ih; let : NeZero Dk := hDk
    refine ⟨Dk * D, inferInstance, mulTensor Uk U, hUk.mulTensor hU.isMPU,
      fun N hN ↦ by rw [mpo_mulTensor, hmpo N hN, pow_succ], ?_⟩
    rw [IsMPU.index_mulTensor hUk hU.isMPU, hidx, hIdxEq, Nat.cast_add, Nat.cast_one]; ring

/-- Finite-order canonical-form-II MPUs have vanishing index. Source: arXiv:2502.20257, 1547. -/
lemma IsMPUCanonicalFormII.index_eq_zero_of_mpo_pow_eq_one (hU : IsMPUCanonicalFormII U)
    {m : ℕ} (hm : 0 < m) (hpow : ∀ N : ℕ, 1 < N → (mpo U N) ^ m = 1) : hU.index = 0 := by
  let : NeZero d := hU.neZero_phys
  obtain ⟨Dm, hDm, Um, hUm, hmpo, hidx⟩ := exists_pow_mpo_index hU m; let : NeZero Dm := hDm
  have hUm0 : hUm.index = 0 := by
    rw [hUm.index_eq_of_mpo_eq (identityMPUTensor_isMPU d) fun N hN ↦ by
      rw [hmpo N (by omega), hpow N hN, mpo_identityMPUTensor], IsMPU.index_identityMPUTensor]
  exact (mul_eq_zero.mp (hidx.symm.trans hUm0)).resolve_left (by exact_mod_cast hm.ne')

/-- Finite-order simple canonical-form-II MPUs satisfy $r[\mathcal U]=d$ and
$\ell[\mathcal U]=d$. Source: arXiv:2502.20257, line 1547. -/
lemma IsMPUCanonicalFormII.sourceRanks_eq_physDim_of_mpo_pow_eq_one
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    {m : ℕ} (hm : 0 < m) (hpow : ∀ N : ℕ, 1 < N → (mpo U N) ^ m = 1) :
    r[U] = d ∧ ℓ[U] = d :=
  hU.sourceRanks_eq_physDim_of_index_eq_zero hsimple (hU.index_eq_zero_of_mpo_pow_eq_one hm hpow)

/-! ### Physical-space truncated symmetry and unitarity -/

/-- A configuration of `N + 2` sites as its two end labels and the interior. -/
def truncatedChainEquiv (d N : ℕ) :
    (Fin d × (Fin N → Fin d) × Fin d) ≃ (Fin (N + 2) → Fin d) :=
  ((Equiv.refl (Fin d)).prodCongr (snocEquiv d N)).trans (consEquiv d (N + 1))

/-- Truncated symmetry (`eq:truncsym`, arXiv:2502.20257, 2062--2099) on the split space. -/
noncomputable def SourceFactors.physicalTruncatedSymmetrySplit (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (N : ℕ) :
    Matrix (Fin d × (Fin N → Fin d) × Fin d) (Fin d × (Fin N → Fin d) × Fin d) ℂ :=
  Matrix.reindex (Equiv.prodCongr el (Equiv.prodCongr (Equiv.refl _) er)) (Equiv.refl _)
    (S.truncatedSymmetry N)

/-- Truncated symmetry (`eq:truncsym`, arXiv:2502.20257) on $(\mathbb{C}^d)^{\otimes(N+2)}$. -/
noncomputable def SourceFactors.physicalTruncatedSymmetry (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (N : ℕ) :
    Matrix (Fin (N + 2) → Fin d) (Fin (N + 2) → Fin d) ℂ :=
  Matrix.reindex (truncatedChainEquiv d N) (truncatedChainEquiv d N)
    (S.physicalTruncatedSymmetrySplit el er N)

/-- Split physical-space unitarity from endpoint unitarity. Source: arXiv:2502.20257, 2062--2099. -/
lemma SourceFactors.physicalTruncatedSymmetrySplit_mem_unitaryGroup (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (N : ℕ)
    (hT : (S.truncatedSymmetry N).IsUnitaryBetween) :
    S.physicalTruncatedSymmetrySplit el er N ∈
      Matrix.unitaryGroup (Fin d × (Fin N → Fin d) × Fin d) ℂ :=
  (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp (hT.reindex _ _ _)

/-- Chain physical-space unitarity from endpoint unitarity. Source: arXiv:2502.20257, 2062--2099. -/
lemma SourceFactors.physicalTruncatedSymmetry_mem_unitaryGroup (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (N : ℕ)
    (hT : (S.truncatedSymmetry N).IsUnitaryBetween) :
    S.physicalTruncatedSymmetry el er N ∈ Matrix.unitaryGroup (Fin (N + 2) → Fin d) ℂ :=
  Matrix.reindex_mem_unitaryGroup (truncatedChainEquiv d N) _
    (S.physicalTruncatedSymmetrySplit_mem_unitaryGroup el er N hT)

/-- Zero-index simple canonical-form-II MPUs yield physical-space unitary truncated symmetries.
Source: arXiv:2502.20257, lines 1547 and 2062--2099. -/
theorem IsMPUCanonicalFormII.physicalTruncatedSymmetry_mem_unitaryGroup_of_index_eq_zero
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (hidx : hU.index = 0) (N : ℕ) :
    let hr := hU.sourceRanks_eq_physDim_of_index_eq_zero hsimple hidx
    let S := sourceFactors U hU.ρ hU.ρ_posDef
    S.physicalTruncatedSymmetrySplit (finCongr hr.2) (finCongr hr.1) N ∈
        Matrix.unitaryGroup (Fin d × (Fin N → Fin d) × Fin d) ℂ ∧
      S.physicalTruncatedSymmetry (finCongr hr.2) (finCongr hr.1) N ∈
        Matrix.unitaryGroup (Fin (N + 2) → Fin d) ℂ :=
  let hT := hU.truncatedSymmetry_isUnitaryBetween hsimple N
  ⟨(sourceFactors U hU.ρ hU.ρ_posDef).physicalTruncatedSymmetrySplit_mem_unitaryGroup _ _ N hT,
    (sourceFactors U hU.ρ hU.ρ_posDef).physicalTruncatedSymmetry_mem_unitaryGroup _ _ N hT⟩

/-- Finite-group MPU representations yield physical-space unitary truncated symmetries.
Source: arXiv:2502.20257, lines 1547 and 2062--2099. -/
theorem GroupFamily.IsRepresentation.physicalTruncatedSymmetry_mem_unitaryGroup
    {G : Type*} [Group G] [Finite G] (F : GroupFamily G (Fin d))
    (hF : F.IsRepresentation) (g : G) (hU : IsMPUCanonicalFormII (F.tensor g)) (N : ℕ) :
    let hr := hF.sourceRanks_eq_physDim F g
    let S := sourceFactors (F.tensor g) hU.ρ hU.ρ_posDef
    S.physicalTruncatedSymmetrySplit (finCongr hr.2) (finCongr hr.1) N ∈
        Matrix.unitaryGroup (Fin d × (Fin N → Fin d) × Fin d) ℂ ∧
      S.physicalTruncatedSymmetry (finCongr hr.2) (finCongr hr.1) N ∈
        Matrix.unitaryGroup (Fin (N + 2) → Fin d) ℂ :=
  let S := sourceFactors (F.tensor g) hU.ρ hU.ρ_posDef
  let hT := hU.truncatedSymmetry_isUnitaryBetween (hF.isSimple g) N
  ⟨S.physicalTruncatedSymmetrySplit_mem_unitaryGroup _ _ N hT,
    S.physicalTruncatedSymmetry_mem_unitaryGroup _ _ N hT⟩

/-! ### Complementary finite-chain relation (`eq:complementary`) -/

/-- A ring cut into the primary arc with its two end sites and the complementary interior. -/
def primaryArcConfigEquiv (d n m : ℕ) :
    ((Fin d × (Fin n → Fin d) × Fin d) × (Fin m → Fin d)) ≃
      (Fin (n + (m + 1) + 1) → Fin d) :=
  ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _))).trans
    (((Equiv.refl _).prodCongr
      (((Equiv.refl _).prodCongr (consEquiv d m)).trans (Fin.appendEquiv n (m + 1)))).trans
      (consEquiv d (n + (m + 1))))

/-- A ring cut into the complementary arc with its two end sites and the primary interior. -/
def complementaryArcConfigEquiv (d n m : ℕ) :
    ((Fin d × (Fin m → Fin d) × Fin d) × (Fin n → Fin d)) ≃
      (Fin (n + (m + 1) + 1) → Fin d) :=
  (⟨fun ⟨⟨b, q, a⟩, p⟩ ↦ ((a, p, b), q), fun ⟨⟨a, p, b⟩, q⟩ ↦ ((b, q, a), p),
    fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ _).trans (primaryArcConfigEquiv d n m)

/-- Primary-arc operator $U^{n+2}\otimes I_q$ (arXiv:2502.20257, `eq:complementary`). -/
noncomputable def SourceFactors.physicalPrimaryArc (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (n m : ℕ) :
    Matrix (Fin (n + (m + 1) + 1) → Fin d) (Fin (n + (m + 1) + 1) → Fin d) ℂ :=
  Matrix.reindex (primaryArcConfigEquiv d n m) (primaryArcConfigEquiv d n m)
    (S.physicalTruncatedSymmetrySplit el er n ⊗ₖ (1 : Matrix (Fin m → Fin d) _ ℂ))

/-- Shared-endpoint complementary operator $I_p\otimes U^{m+2}_{(b,q,a)}$ (arXiv:2502.20257,
`eq:complementary`; `docs/paper-gaps/fbc25_complementary_truncation_shared_endpoints.tex`). -/
noncomputable def SourceFactors.physicalComplementaryArc (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (n m : ℕ) :
    Matrix (Fin (n + (m + 1) + 1) → Fin d) (Fin (n + (m + 1) + 1) → Fin d) ℂ :=
  Matrix.reindex (complementaryArcConfigEquiv d n m) (complementaryArcConfigEquiv d n m)
    (S.physicalTruncatedSymmetrySplit el er m ⊗ₖ (1 : Matrix (Fin n → Fin d) _ ℂ))

private noncomputable def SourceFactors.virtualUnitaryGauge {W : MPOTensor d D}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors W ρ)
    (hu : (SourceFactors.sourceU W S).IsUnitaryBetween) (z : Matrix.unitaryGroup (Fin D) ℂ) :
    SourceFactors (virtualSandwich (z : Matrix (Fin D) (Fin D) ℂ) W
        (star (z : Matrix (Fin D) (Fin D) ℂ)))
      ((star (z : Matrix (Fin D) (Fin D) ℂ)).transpose * ρ *
        (z : Matrix (Fin D) (Fin D) ℂ).transpose) := by
  let Z : Matrix (Fin D) (Fin D) ℂ := z; let V := virtualSandwich Z W (star Z)
  let er : Fin r[W] ≃ Fin r[V] := (finCongr (source_rank_virtual_unitary_sandwich W z).1).symm
  let el : Fin ℓ[W] ≃ Fin ℓ[V] := (finCongr (source_rank_virtual_unitary_sandwich W z).2).symm
  let I : Matrix (Fin d) (Fin d) ℂ := 1; let L₁ := I ⊗ₖ (star Z).transpose
  let R₁ := Z.transpose ⊗ₖ I; let R₂ := I ⊗ₖ star Z
  have hp := transported_source_factor_premises_at_selected_ranks W z S hu
  refine
    { X₁ := Matrix.reindex (Equiv.refl _) er (L₁ * S.X₁),
      Y₁ := Matrix.reindex er (Equiv.refl _) (S.Y₁ * R₁),
      Z₁ := Matrix.reindex (Equiv.refl _) er (R₁ᴴ * S.Z₁),
      X₂ := Matrix.reindex (Equiv.refl _) el ((Z ⊗ₖ I) * S.X₂),
      Y₂ := Matrix.reindex el (Equiv.refl _) (S.Y₂ * R₂),
      Z₂ := Matrix.reindex (Equiv.refl _) el (R₂ᴴ * S.Z₂),
      sourceCutM₁_eq := hp.1, sourceCutM₂_eq := hp.2.1, X₁_weighted_isometry := ?_,
      X₂_isometry := hp.2.2.2.2.1, Y₁_mul_Z₁ := hp.2.2.1, Y₂_mul_Z₂ := hp.2.2.2.1 }
  have hZt : Z.transpose * (star Z).transpose = 1 := by
    rw [← Matrix.transpose_mul, Unitary.coe_star_mul_self, Matrix.transpose_one]
  have hL₁h : L₁ᴴ = I ⊗ₖ Z.transpose := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]; congr 1
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.star_apply]
  let ρ' := (star Z).transpose * ρ * Z.transpose
  have hmid : Z.transpose * ρ' * (star Z).transpose = ρ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZt, Matrix.one_mul, Matrix.mul_assoc, hZt,
      Matrix.mul_one]
  rw [Matrix.conjTranspose_reindex, ← Matrix.reindex_refl_refl (sourceWeight _), reindex_mul,
    reindex_mul, Matrix.conjTranspose_mul, hL₁h,
    show S.X₁ᴴ * (I ⊗ₖ Z.transpose) *
        sourceWeight (α := Fin d) ρ' * (L₁ * S.X₁) = 1 from by
      calc _ = S.X₁ᴴ * ((I ⊗ₖ Z.transpose) * (I ⊗ₖ ρ') *
            (I ⊗ₖ (star Z).transpose)) * S.X₁ := by
            simp only [sourceWeight, L₁, I, Matrix.mul_assoc]
        _ = 1 := by
            simp only [← Matrix.mul_kronecker_mul, I, Matrix.one_mul, hmid]
            exact S.X₁_weighted_isometry]
  exact Matrix.reindexLinearEquiv_one ℂ ℂ _

private lemma SourceFactors.truncatedSymmetry_virtualUnitaryGauge {W : MPOTensor d D}
    {ρ : Matrix (Fin D) (Fin D) ℂ} (S : SourceFactors W ρ)
    (hu : (SourceFactors.sourceU W S).IsUnitaryBetween) (z : Matrix.unitaryGroup (Fin D) ℂ)
    (N : ℕ) :
    let V := virtualSandwich (z : Matrix (Fin D) (Fin D) ℂ) W
      (star (z : Matrix (Fin D) (Fin D) ℂ))
    let er : Fin r[W] ≃ Fin r[V] := (finCongr (source_rank_virtual_unitary_sandwich W z).1).symm
    let el : Fin ℓ[W] ≃ Fin ℓ[V] :=
      (finCongr (source_rank_virtual_unitary_sandwich W z).2).symm
    (S.virtualUnitaryGauge hu z).truncatedSymmetry N =
      Matrix.reindex (Equiv.prodCongr el (Equiv.prodCongr (Equiv.refl _) er)) (Equiv.refl _)
        (S.truncatedSymmetry N) := by
  intro V er el; let Z : Matrix (Fin D) (Fin D) ℂ := z; ext ⟨l, σ, r⟩ ⟨a, τ, b⟩
  let A : Matrix (Fin 1) (Fin D) ℂ := fun _ γ ↦ S.Y₂ (el.symm l) (a, γ)
  let B : Matrix (Fin D) (Fin 1) ℂ := fun δ _ ↦ S.Y₁ (er.symm r) (δ, b)
  have hY₂ (α : Fin D) : (S.virtualUnitaryGauge hu z).Y₂ l (a, α) = (A * star Z) 0 α := by
    simp only [SourceFactors.virtualUnitaryGauge, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      A, el, Z]; rfl
  have hY₁ (β : Fin D) : (S.virtualUnitaryGauge hu z).Y₁ r (β, b) = (Z * B) β 0 := by
    simp only [SourceFactors.virtualUnitaryGauge, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, B, er, Z]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change ∑ α, ∑ β, (S.virtualUnitaryGauge hu z).Y₂ l (a, α) *
      evalWord V (List.ofFn σ) (List.ofFn τ) α β *
      (S.virtualUnitaryGauge hu z).Y₁ r (β, b) = _
  rw [evalWord_virtualSandwich Z W (star Z) (Unitary.coe_star_mul_self z) _ _]
  simp_rw [hY₂, hY₁, sum_mul_three]
  let M := evalWord W (List.ofFn σ) (List.ofFn τ)
  rw [show (A * star Z) * (Z * M * star Z) * (Z * B) = A * M * B from by
    calc _ = A * (star Z * Z) * (M * (star Z * Z) * B) := by simp only [Matrix.mul_assoc]
      _ = A * M * B := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc],
    ← sum_mul_three]; rfl

/-- Complementary finite-chain relation (`eq:complementary`) for a zero-index simple MPU and
its physical adjoint. Source: arXiv:2502.20257, `eq:compat` and `eq:complementary` (2176--2181). -/
theorem IsMPUCanonicalFormII.physicalPrimaryArc_mul_mpo_physicalAdjointTensor
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (hr : r[U] = d) (hl : ℓ[U] = d)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (n m : ℕ) :
    let S := sourceFactors U hU.ρ hU.ρ_posDef
    let Sadj := SourceFactors.physicalAdjoint hU hsimple S
      (hr.trans (Fintype.card_fin d).symm) (hl.trans (Fintype.card_fin d).symm)
    let elAdj := (finCongr (leftRank_physicalAdjointTensor U)).trans er
    let erAdj := (finCongr (rightRank_physicalAdjointTensor U)).trans el
    S.physicalPrimaryArc el er n m * mpo (MPOTensor.physicalAdjointTensor U) (n + (m + 1) + 1) =
      Sadj.physicalComplementaryArc elAdj erAdj n m := by classical
  intro S Sadj elAdj erAdj; let Uadj := MPOTensor.physicalAdjointTensor U
  let er₀ : Fin ℓ[U] ≃ Fin r[Uadj] := finCongr (rightRank_physicalAdjointTensor U).symm
  let el₀ : Fin r[U] ≃ Fin ℓ[Uadj] := finCongr (leftRank_physicalAdjointTensor U).symm
  have hB (a₁ b₁ : Fin d) (p₁ p' : Fin n → Fin d) (t : Fin r[Uadj]) (s : Fin ℓ[Uadj]) :
      sourcePeriodicArcB Uadj Sadj.X₁ Sadj.X₂ n (a₁, p₁, b₁) (t, p', s) =
        (S.truncatedSymmetry n)ᴴ (a₁, p₁, b₁) (er₀.symm t, p', el₀.symm s) := by
    simp only [sourcePeriodicArcB, Sadj, Uadj, SourceFactors.physicalAdjoint, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.conjTranspose_apply,
      evalWord_physicalAdjointTensor U (List.ofFn p₁) (List.ofFn p') (by simp), Matrix.map_apply,
      SourceFactors.truncatedSymmetry, truncatedSymmetryOfEndpoints, er₀, el₀]
    rw [star_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  ext r c
  obtain ⟨⟨⟨a, p, b⟩, q⟩, rfl⟩ := (primaryArcConfigEquiv d n m).surjective r
  obtain ⟨⟨⟨a', p', b'⟩, q'⟩, rfl⟩ := (primaryArcConfigEquiv d n m).surjective c
  rw [Matrix.mul_apply, ← (primaryArcConfigEquiv d n m).sum_comp, Fintype.sum_prod_type]
  change _ = Sadj.physicalComplementaryArc elAdj erAdj n m
    (complementaryArcConfigEquiv d n m ((b, q, a), p))
    (complementaryArcConfigEquiv d n m ((b', q', a'), p'))
  simp only [SourceFactors.physicalPrimaryArc, SourceFactors.physicalComplementaryArc,
    SourceFactors.physicalTruncatedSymmetrySplit, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ x : Fin d × (Fin n → Fin d) × Fin d,
    S.truncatedSymmetry n (el.symm a, p, er.symm b) x *
    mpo Uadj (n + (m + 1) + 1) (Fin.cons x.1 (Fin.append x.2.1 (Fin.cons x.2.2 q)))
      (Fin.cons a' (Fin.append p' (Fin.cons b' q')))) = _
  simp_rw [mpo_two_marked_entry_eq_sourcePeriodic_sewing Uadj Sadj.X₁ Sadj.Y₁ Sadj.X₂
    Sadj.Y₂ Sadj.sourceCutM₁_eq Sadj.sourceCutM₂_eq _ a' _ b' _ p' q q', hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ t : Fin r[Uadj], ∑ s : Fin ℓ[Uadj],
      ((S.truncatedSymmetry n * (S.truncatedSymmetry n)ᴴ)
        (el.symm a, p, er.symm b) (er₀.symm t, p', el₀.symm s)) *
      sourcePeriodicArcA Uadj Sadj.Y₁ Sadj.Y₂ m (s, q, t) (b', q', a')
  · refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [(hU.truncatedSymmetry_isUnitaryBetween hsimple n).2]
  simp only [Matrix.one_apply, Prod.mk.injEq, Equiv.eq_symm_apply]
  by_cases hp : p = p'
  · subst hp; simp only [true_and, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]; rfl
  · simp [hp]

private lemma physicalAdjoint_truncatedSymmetry_isUnitaryBetween (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hr : r[U] = d) (hl : ℓ[U] = d) (m : ℕ) :
    let Sadj := SourceFactors.physicalAdjoint hU hsimple (sourceFactors U hU.ρ hU.ρ_posDef)
      (hr.trans (Fintype.card_fin d).symm) (hl.trans (Fintype.card_fin d).symm)
    (Sadj.truncatedSymmetry m).IsUnitaryBetween := by
  intro Sadj; let elAdj := (finCongr (leftRank_physicalAdjointTensor U)).trans (finCongr hr)
  let erAdj := (finCongr (rightRank_physicalAdjointTensor U)).trans (finCongr hl)
  have hCompU : (Sadj.physicalComplementaryArc elAdj erAdj 0 m).IsUnitaryBetween := by
    rw [← hU.physicalPrimaryArc_mul_mpo_physicalAdjointTensor hsimple hr hl
      (finCongr hl) (finCongr hr) 0 m]
    refine ((((hU.truncatedSymmetry_isUnitaryBetween hsimple 0).reindex _ _ _).kronecker _ _
      (by simp [Matrix.IsUnitaryBetween, Matrix.IsIsometry, Matrix.IsCoisometry])).reindex _ _ _
      ).mul _ _ ?_
    rw [show mpo (MPOTensor.physicalAdjointTensor U) (0 + (m + 1) + 1) =
        (mpo U (0 + (m + 1) + 1))ᴴ from
      Matrix.ext fun σ τ ↦ mpo_physicalAdjointTensor U _ σ τ]
    exact ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr
      (hU.isMPU.mpo_mem_unitaryGroup (by omega))).conjTranspose _
  let e0 := (Equiv.prodUnique (Fin d × (Fin m → Fin d) × Fin d) (Fin 0 → Fin d)).symm
  let eOut := (Equiv.prodCongr elAdj (Equiv.prodCongr (Equiv.refl (Fin m → Fin d)) erAdj)).symm
  rw [show Sadj.truncatedSymmetry m = Matrix.reindex (eOut.symm.trans
      (e0.trans (complementaryArcConfigEquiv d 0 m))).symm
      (e0.trans (complementaryArcConfigEquiv d 0 m)).symm
      (Sadj.physicalComplementaryArc elAdj erAdj 0 m) from Matrix.ext fun ⟨_, _, _⟩ _ ↦ by
    simp [SourceFactors.physicalComplementaryArc, SourceFactors.physicalTruncatedSymmetrySplit,
      e0, eOut, Matrix.kroneckerMap_apply]]
  exact hCompU.reindex _ _ _

/-- Complementary finite-chain relation (`eq:complementary`) for a finite-group MPU
representation: $U_g^{n+2} U_{g^{-1}}^{(n+m+2)} = U_{g^{-1},\mathrm{comp}}^{m+2}$.
Source: arXiv:2502.20257, `eq:defT`, `eq:compat`, `eq:complementary` (2176--2181). -/
theorem GroupFamily.IsRepresentation.exists_complementary_physicalTruncatedSymmetry
    {G : Type*} [Group G] [Finite G] (F : GroupFamily G (Fin d)) (hF : F.IsRepresentation)
    (hcanonical : ∀ x : G, MPTensor.IsLeftCanonical (normalizedFlattening (F.tensor x)))
    (g : G) (hU : IsMPUCanonicalFormII (F.tensor g)) :
    let hrg := hF.sourceRanks_eq_physDim F g
    let hrinv := hF.sourceRanks_eq_physDim F g⁻¹
    let S := sourceFactors (F.tensor g) hU.ρ hU.ρ_posDef
    ∃ (ρinv : Matrix (Fin (F.bondDim g⁻¹)) (Fin (F.bondDim g⁻¹)) ℂ)
      (Sinv : SourceFactors (F.tensor g⁻¹) ρinv),
      (∀ m : ℕ, (Sinv.truncatedSymmetry m).IsUnitaryBetween) ∧
      ∀ n m : ℕ, S.physicalPrimaryArc (finCongr hrg.2) (finCongr hrg.1) n m *
          mpo (F.tensor g⁻¹) (n + (m + 1) + 1) =
        Sinv.physicalComplementaryArc (finCongr hrinv.2) (finCongr hrinv.1) n m := by
  intro hrg hrinv S; let T := hF.daggerInverseGauge F hcanonical g
  let TM : Matrix (Fin (F.bondDim g)) (Fin (F.bondDim g)) ℂ := T
  let Sadj := SourceFactors.physicalAdjoint hU (hF.isSimple g) S
    (hrg.1.trans (Fintype.card_fin d).symm) (hrg.2.trans (Fintype.card_fin d).symm)
  have huAdj := hU.physicalAdjointTensor.sourceFactors_sourceU_isUnitaryBetween
    (hU.isMPUSimple_physicalAdjointTensor (hF.isSimple g)) Sadj
  let V := virtualSandwich TM (MPOTensor.physicalAdjointTensor (F.tensor g)) (star TM)
  have hWrap : ∀ {D₂ : ℕ} (h : F.bondDim g = D₂) (W : MPOTensor d D₂)
      (hW : MPSTensor.reindex h V = W) (hWrank : r[W] = d ∧ ℓ[W] = d),
      ∃ (ρW : Matrix (Fin D₂) (Fin D₂) ℂ) (SW : SourceFactors W ρW),
        (∀ m : ℕ, (SW.truncatedSymmetry m).IsUnitaryBetween) ∧
        ∀ n m : ℕ, S.physicalPrimaryArc (finCongr hrg.2) (finCongr hrg.1) n m *
            mpo (F.tensor g⁻¹) (n + (m + 1) + 1) =
          SW.physicalComplementaryArc (finCongr hWrank.2) (finCongr hWrank.1) n m := by
    intro D₂ h W hW hWrank; subst h; obtain rfl : V = W := by simpa using hW
    refine ⟨_, Sadj.virtualUnitaryGauge huAdj T, fun m ↦ ?_, fun n m ↦ ?_⟩
    · rw [Sadj.truncatedSymmetry_virtualUnitaryGauge huAdj T m]
      exact (physicalAdjoint_truncatedSymmetry_isUnitaryBetween hU (hF.isSimple g) hrg.1 hrg.2 m
        ).reindex _ _ _
    · rw [← hF.mpo_physicalAdjointTensor_eq_inv F g (n + (m + 1) + 1) (by omega),
        hU.physicalPrimaryArc_mul_mpo_physicalAdjointTensor (hF.isSimple g)
          hrg.1 hrg.2 (finCongr hrg.2) (finCongr hrg.1) n m]
      ext r c
      obtain ⟨⟨⟨b, q, a⟩, p⟩, rfl⟩ := (complementaryArcConfigEquiv d n m).surjective r
      obtain ⟨⟨⟨b', q', a'⟩, p'⟩, rfl⟩ :=
        (complementaryArcConfigEquiv d n m).surjective c
      simp only [SourceFactors.physicalComplementaryArc,
        SourceFactors.physicalTruncatedSymmetrySplit, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Sadj.truncatedSymmetry_virtualUnitaryGauge huAdj T m]; congr 2
  refine hWrap (hF.bondDim_inv F g) (F.tensor g⁻¹) ?_ hrinv
  have hTT : TM * TMᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp T.property
  have hInvFlat : inverseFlattening F hF g = V := funext fun ⟨i, j⟩ ↦ by
    dsimp only [V]
    rw [virtualSandwich_apply, hF.physicalAdjointTensor_eq_daggerInverseGauge F hcanonical g _,
      Matrix.star_eq_conjTranspose]
    calc _ = (TM * TMᴴ) * inverseFlattening F hF g (i, j) * (TM * TMᴴ) := by
            rw [hTT, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [TM, T, Matrix.mul_assoc]
  rw [← hInvFlat, inverseFlattening]; funext i; ext a b; simp [MPSTensor.reindex]

/-! ### Interior local operator action -/

private def stdWindowEquiv (d : ℕ) {pre k suf H : ℕ} (hH : pre + k + suf = H) :
    (((Fin pre → Fin d) × (Fin suf → Fin d)) × (Fin k → Fin d)) ≃ (Fin H → Fin d) :=
  (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc _ _ _).symm).trans (((Fin.appendEquiv pre k).prodCongr (Equiv.refl _)).trans
      ((Fin.appendEquiv (pre + k) suf).trans (Equiv.arrowCongr (finCongr hH) (Equiv.refl _))))

private lemma ofFn_stdWindowEquiv {pre k suf H : ℕ} (hH : pre + k + suf = H)
    (u : Fin pre → Fin d) (v : Fin suf → Fin d) (y : Fin k → Fin d) :
    List.ofFn (stdWindowEquiv d hH ((u, v), y)) = List.ofFn u ++ List.ofFn y ++ List.ofFn v := by
  subst hH; change List.ofFn (Fin.append (Fin.append u y) v) = _
  rw [List.ofFn_fin_append, List.ofFn_fin_append]

private lemma ofFn_truncatedChainEquiv {N : ℕ} (a b : Fin d) (σ : Fin N → Fin d) :
    List.ofFn (truncatedChainEquiv d N (a, σ, b)) = a :: (List.ofFn σ ++ [b]) := by
  change List.ofFn (Fin.cons a (Fin.snoc σ b)) = _; rw [List.ofFn_cons, List.ofFn_snoc]

private lemma stdWindowEquiv_apply_chainWindow {pre k suf H : ℕ} (hH : pre + k + suf = H)
    (u : Fin pre → Fin d) (v : Fin suf → Fin d) (y : Fin k → Fin d) (j : Fin k) :
    stdWindowEquiv d hH ((u, v), y) (ManyBody.chainWindow pre (by omega) j) = y j := by
  subst hH
  change Fin.append (Fin.append u y) v ⟨pre + j.val, by omega⟩ = y j
  have h1 : (⟨pre + j.val, by omega⟩ : Fin (pre + k + suf)) =
      Fin.castAdd suf (Fin.natAdd pre j) := Fin.ext rfl
  rw [h1, Fin.append_left, Fin.append_right]

private lemma placeAlong_chainWindow_eq_stdWindowEquiv {pre k suf H : ℕ} (hH : pre + k + suf = H)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow pre (by omega)) O =
      Matrix.reindex (stdWindowEquiv d hH) (stdWindowEquiv d hH)
        ((1 : Matrix ((Fin pre → Fin d) × (Fin suf → Fin d)) _ ℂ) ⊗ₖ O) := by
  ext r c
  obtain ⟨⟨⟨u, v⟩, y⟩, rfl⟩ := (stdWindowEquiv d hH).surjective r
  obtain ⟨⟨⟨u', v'⟩, y'⟩, rfl⟩ := (stdWindowEquiv d hH).surjective c
  rw [ManyBody.placeAlong_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hExt :
      (∀ i : Fin H, (∀ j : Fin k, ManyBody.chainWindow pre (by omega) j ≠ i) →
        stdWindowEquiv d hH ((u, v), y) i = stdWindowEquiv d hH ((u', v'), y') i) ↔
        (u, v) = (u', v') := by
    subst hH
    constructor
    · intro h
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · have hi := h (Fin.castAdd suf (Fin.castAdd k i)) fun j hj ↦ by
          have := congrArg Fin.val hj; simp at this; omega
        simpa [stdWindowEquiv, Fin.append_left] using hi
      · have hi := h (Fin.natAdd (pre + k) i) fun j hj ↦ by
          have := congrArg Fin.val hj; simp at this; omega
        simpa [stdWindowEquiv, Fin.append_right] using hi
    · rintro h i hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      change Fin.append (Fin.append u y) v i = Fin.append (Fin.append u y') v i
      by_cases h1 : i.val < pre + k
      · have hlt : i.val < pre := by
          by_contra hge
          exact hi ⟨i.val - pre, by omega⟩ (Fin.ext (by simp; omega))
        have hcast : i = Fin.castAdd suf (Fin.castAdd k ⟨i.val, hlt⟩) := Fin.ext rfl
        rw [hcast, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
      · have hcast : i = Fin.natAdd (pre + k) ⟨i.val - (pre + k), by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hcast, Fin.append_right, Fin.append_right]
  by_cases h : (u, v) = (u', v')
  · rw [ite_eq_left (hExt.mpr h), ite_eq_left h]
    congr 1 <;> funext j <;> exact stdWindowEquiv_apply_chainWindow hH _ _ _ j
  · rw [ite_eq_right (mt hExt.mp h), ite_eq_right h]

private lemma placeAlong_chainWindow_eq_reindex {E : Type*} [DecidableEq E] {pre k suf H : ℕ}
    (hH : pre + k + suf = H) (e : (E × (Fin k → Fin d)) ≃ (Fin H → Fin d))
    (eExt : E ≃ ((Fin pre → Fin d) × (Fin suf → Fin d)))
    (he : ∀ u x, e (u, x) = stdWindowEquiv d hH (eExt u, x))
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow pre (by omega)) O =
      Matrix.reindex e e ((1 : Matrix E E ℂ) ⊗ₖ O) := by
  rw [placeAlong_chainWindow_eq_stdWindowEquiv hH O]
  ext r c; obtain ⟨⟨u, x⟩, rfl⟩ := e.surjective r
  obtain ⟨⟨u', x'⟩, rfl⟩ := e.surjective c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [he, he]; simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma placeAlong_chainWindow_congr (p₁ p₂ : ℕ) {k H : ℕ} (hp : p₁ = p₂)
    (h₁ : p₁ + k ≤ H) (h₂ : p₂ + k ≤ H) (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow p₁ h₁) O =
      ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow p₂ h₂) O := by
  subst hp; rfl

private lemma conj_of_twoLayer {E₁ E₂ C₁ C₂ E₃ X : Type*}
    [Fintype E₁] [Finite E₂] [Fintype C₁] [Finite C₂] [Fintype E₃] [Fintype X]
    [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E₃]
    (U : Matrix X X ℂ) (O : Matrix C₁ C₁ ℂ) (B : Matrix C₂ (E₃ × C₁) ℂ)
    (A : Matrix (E₂ × E₃) E₁ ℂ) (eIn : (E₁ × C₁) ≃ X) (eOut : (E₂ × C₂) ≃ X)
    (hA : A * Aᴴ = 1)
    (hU : ∀ u₁ x₁ u₂ x₂, U (eOut (u₂, x₂)) (eIn (u₁, x₁)) =
      ∑ z : E₃, B x₂ (z, x₁) * A (u₂, z) u₁) :
    U * Matrix.reindex eIn eIn ((1 : Matrix E₁ E₁ ℂ) ⊗ₖ O) * Uᴴ =
      Matrix.reindex eOut eOut ((1 : Matrix E₂ E₂ ℂ) ⊗ₖ
        (B * ((1 : Matrix E₃ E₃ ℂ) ⊗ₖ O) * Bᴴ)) := by classical
  let _ : Fintype E₂ := Fintype.ofFinite E₂; let _ : Fintype C₂ := Fintype.ofFinite C₂
  let eMid := (Equiv.prodAssoc E₂ E₃ C₁).symm
  let Top : Matrix (E₂ × C₂) (E₂ × (E₃ × C₁)) ℂ := (1 : Matrix E₂ _ ℂ) ⊗ₖ B
  let Bot : Matrix ((E₂ × E₃) × C₁) (E₁ × C₁) ℂ := A ⊗ₖ (1 : Matrix C₁ _ ℂ)
  let BotR := Matrix.reindex eMid.symm (Equiv.refl _) Bot
  have hFac : U = Matrix.reindex eOut eIn (Top * BotR) := by
    ext r c; obtain ⟨⟨u₂, x₂⟩, rfl⟩ := eOut.surjective r
    obtain ⟨⟨u₁, x₁⟩, rfl⟩ := eIn.surjective c; rw [hU]
    simp [Top, BotR, Bot, eMid, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, Finset.sum_ite_irrel]
  have hBot : BotR * ((1 : Matrix E₁ E₁ ℂ) ⊗ₖ O) * BotRᴴ =
      (1 : Matrix E₂ E₂ ℂ) ⊗ₖ ((1 : Matrix E₃ E₃ ℂ) ⊗ₖ O) := by
    rw [show BotR * ((1 : Matrix E₁ E₁ ℂ) ⊗ₖ O) * BotRᴴ =
        Matrix.reindex eMid.symm eMid.symm ((1 : Matrix (E₂ × E₃) _ ℂ) ⊗ₖ O) from by
      rw [Matrix.conjTranspose_reindex,
        ← Matrix.reindex_refl_refl ((1 : Matrix E₁ _ ℂ) ⊗ₖ O), reindex_mul, reindex_mul]
      simp only [Bot, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, hA, Matrix.mul_one, Matrix.one_mul]]
    ext ⟨u, z, x⟩ ⟨u', z', x'⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eMid, Equiv.symm_symm,
      Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hu : u = u' <;> by_cases hz : z = z' <;> simp [hu, hz]
  rw [hFac, Matrix.conjTranspose_reindex, reindex_mul, reindex_mul, Matrix.conjTranspose_mul]
  congr 1
  calc _ = Top * (BotR * ((1 : Matrix E₁ E₁ ℂ) ⊗ₖ O) * BotRᴴ) * Topᴴ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hBot]; simp only [Top, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma conj_adjoint_eq_of_conj_eq {X : Type*} [Fintype X] [DecidableEq X]
    {U M O Q : Matrix X X ℂ} (hU : Uᴴ * U = 1) (hM : M * Mᴴ = 1)
    (hBack : Mᴴ * O * M = Q) (hFwd : U * Q * Uᴴ = M * Q * Mᴴ) :
    Uᴴ * O * U = Mᴴ * O * M := by
  have hConj : U * Q * Uᴴ = O := by
    rw [hFwd, ← hBack]; simp only [Matrix.mul_assoc]
    rw [hM, Matrix.mul_one, ← Matrix.mul_assoc, hM, Matrix.one_mul]
  rw [hBack, ← hConj]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]

private noncomputable def SourceFactors.forwardLightconeLayer (S : SourceFactors U ρ) (k : ℕ) :
    Matrix (Fin (k + 2) → Fin d) ((Fin r[U] × Fin ℓ[U]) × (Fin k → Fin d)) ℂ :=
  fun y ⟨⟨t, s⟩, x'⟩ ↦
    let m := (truncatedChainEquiv d k).symm y
    sourcePeriodicArcB U S.X₁ S.X₂ k (m.1, m.2.1, m.2.2) (t, x', s)

private lemma SourceFactors.truncatedSymmetry_threePart_apply (S : SourceFactors U ρ)
    {N p k q : ℕ} (l : Fin ℓ[U]) (r : Fin r[U]) (a₀ b₀ ia ib ja jb : Fin d)
    (σ τ : Fin N → Fin d) (u u' : Fin p → Fin d)
    (x x' : Fin k → Fin d) (w w' : Fin q → Fin d)
    (hσ : List.ofFn σ = List.ofFn u ++ ia :: (List.ofFn x ++ ib :: List.ofFn w))
    (hτ : List.ofFn τ = List.ofFn u' ++ ja :: (List.ofFn x' ++ jb :: List.ofFn w')) :
    S.truncatedSymmetry N (l, σ, r) (a₀, τ, b₀) =
      ∑ t : Fin r[U], ∑ s : Fin ℓ[U], S.truncatedSymmetry p (l, u, t) (a₀, u', ja) *
        sourcePeriodicArcB U S.X₁ S.X₂ k (ia, x, ib) (t, x', s) *
        S.truncatedSymmetry q (s, w, r) (jb, w', b₀) := by
  let P := evalWord U (List.ofFn u) (List.ofFn u')
  let M := evalWord U (List.ofFn x) (List.ofFn x')
  let Q := evalWord U (List.ofFn w) (List.ofFn w')
  let A₀ : Matrix (Fin 1) (Fin D) ℂ := fun _ α ↦ S.Y₂ l (a₀, α)
  let B₀ : Matrix (Fin D) (Fin 1) ℂ := fun β _ ↦ S.Y₁ r (β, b₀)
  let C₁ : Matrix (Fin D) (Fin r[U]) ℂ := fun α t ↦ S.Y₁ t (α, ja)
  let D₁ : Matrix (Fin r[U]) (Fin D) ℂ := fun t β ↦ S.X₁ (ia, β) t
  let E₁ : Matrix (Fin D) (Fin ℓ[U]) ℂ := fun α s ↦ S.X₂ (α, ib) s
  let F₁ : Matrix (Fin ℓ[U]) (Fin D) ℂ := fun s β ↦ S.Y₂ s (jb, β)
  have hUa : U (ia, ja) = C₁ * D₁ := Matrix.ext fun α β ↦ by
    have h := congrArg (fun Z ↦ Z (ia, β) (α, ja)) S.sourceCutM₁_eq
    simp only [sourceCutM₁_apply, Matrix.mul_apply, C₁, D₁] at h ⊢
    exact h.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hUb : U (ib, jb) = E₁ * F₁ := Matrix.ext fun α β ↦
    congrArg (fun Z ↦ Z (α, ib) (jb, β)) S.sourceCutM₂_eq
  let L := A₀ * P * C₁; let Mid := D₁ * M * E₁; let R := F₁ * Q * B₀
  rw [show S.truncatedSymmetry N (l, σ, r) (a₀, τ, b₀) = (L * Mid * R) 0 0 from by
    change (∑ α, ∑ β,
      A₀ 0 α * evalWord U (List.ofFn σ) (List.ofFn τ) α β * B₀ β 0) = _
    rw [hσ, hτ, evalWord_append U _ _ _ _ (by simp), evalWord_cons,
      evalWord_append U _ _ _ _ (by simp), evalWord_cons, sum_mul_three, hUa, hUb]
    simp only [P, M, Q, L, Mid, R, Matrix.mul_assoc]]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr₂ fun t _ s _ ↦ ?_
  rw [show L 0 t = _ from (sum_mul_three A₀ P C₁ 0 t).symm,
    show Mid t s = _ from (sum_mul_three D₁ M E₁ t s).symm,
    show R s 0 = _ from (sum_mul_three F₁ Q B₀ s 0).symm]; rfl

private lemma split_truncatedChainEquiv_symm {N : ℕ} (f : Fin (N + 2) → Fin d)
    (a₁ b₁ : Fin d) (w : List (Fin d)) (hw : w.length = N)
    (hf : List.ofFn f = a₁ :: (w ++ [b₁])) :
    let g := (truncatedChainEquiv d N).symm f
    g = (a₁, g.2.1, b₁) ∧ List.ofFn g.2.1 = w := by
  intro g
  have hL1 := (ofFn_truncatedChainEquiv g.1 g.2.2 g.2.1).symm.trans
    ((congrArg List.ofFn ((truncatedChainEquiv d N).apply_symm_apply f)).trans hf)
  obtain ⟨h1, h2⟩ := List.cons.inj hL1
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [List.length_ofFn, hw])
  exact ⟨Prod.ext h1 (Prod.ext rfl (List.cons.inj h4).1), h3⟩

private lemma SourceFactors.physicalTruncatedSymmetry_conj_interior_local (S : SourceFactors U ρ)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (p k q : ℕ)
    (hp : (S.truncatedSymmetry p).IsUnitaryBetween)
    (hq : (S.truncatedSymmetry q).IsUnitaryBetween)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    let N := p + 1 + k + (1 + q)
    let Uphys := S.physicalTruncatedSymmetry el er N
    Uphys * ManyBody.placeAlong (X := fun _ : Fin (N + 2) ↦ Fin d)
          (ManyBody.chainWindow (p + 1 + 1) (by omega)) O * Uphysᴴ =
      ManyBody.placeAlong (X := fun _ : Fin (N + 2) ↦ Fin d)
          (ManyBody.chainWindow (p + 1) (by omega))
        (S.forwardLightconeLayer k *
          ((1 : Matrix (Fin r[U] × Fin ℓ[U]) (Fin r[U] × Fin ℓ[U]) ℂ) ⊗ₖ O) *
          (S.forwardLightconeLayer k)ᴴ) := by classical
  intro N Uphys
  have hL : (p + 1) + (k + 2) + (q + 1) = N + 2 := by omega
  have hO : (p + 1 + 1) + k + ((q + 1) + 1) = N + 2 := by omega
  let eExtOut := (consEquiv d p).prodCongr (snocEquiv d q)
  let eExtIn :=
    (((Equiv.prodAssoc _ _ _).symm.trans ((consEquiv d p).prodCongr (Equiv.refl _))).trans
      (snocEquiv d (p + 1))).prodCongr
    (((Equiv.refl _).prodCongr (snocEquiv d q)).trans (consEquiv d (q + 1)))
  let eOut := (eExtOut.prodCongr (Equiv.refl _)).trans (stdWindowEquiv d hL)
  let eIn := (eExtIn.prodCongr (Equiv.refl _)).trans (stdWindowEquiv d hO)
  let eA : (((Fin d × (Fin p → Fin d)) × ((Fin q → Fin d) × Fin d)) ×
      (Fin r[U] × Fin ℓ[U])) ≃
      ((Fin d × (Fin p → Fin d) × Fin r[U]) × (Fin ℓ[U] × (Fin q → Fin d) × Fin d)) :=
    ⟨fun ⟨⟨⟨a, u⟩, ⟨w, b⟩⟩, ⟨t, s⟩⟩ ↦ ((a, u, t), (s, w, b)),
      fun ⟨⟨a, u, t⟩, ⟨s, w, b⟩⟩ ↦ (((a, u), (w, b)), (t, s)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let A := Matrix.reindex eA.symm (Equiv.refl _)
    (Matrix.reindex (Equiv.prodCongr el (Equiv.refl _)) (Equiv.refl _)
        (S.truncatedSymmetry p) ⊗ₖ
      Matrix.reindex (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) er))
        (Equiv.refl _) (S.truncatedSymmetry q))
  rw [placeAlong_chainWindow_eq_reindex hO eIn eExtIn (fun _ _ ↦ rfl) O,
    placeAlong_chainWindow_eq_reindex hL eOut eExtOut (fun _ _ ↦ rfl)]
  refine conj_of_twoLayer Uphys O (S.forwardLightconeLayer k) A eIn eOut
    (((hp.reindex _ _ _).kronecker _ _ (hq.reindex _ _ _)).reindex _ _ _).2 ?_
  rintro ⟨⟨a₀', u', ja⟩, ⟨jb, w', b₀'⟩⟩ x' ⟨⟨a₀, u⟩, ⟨w, b₀⟩⟩ y
  obtain ⟨⟨ia, x, ib⟩, rfl⟩ := (truncatedChainEquiv d k).surjective y
  obtain ⟨hR1, hR2⟩ := split_truncatedChainEquiv_symm
    (eOut (((a₀, u), (w, b₀)), truncatedChainEquiv d k (ia, x, ib))) a₀ b₀
    (List.ofFn u ++ ia :: (List.ofFn x ++ ib :: List.ofFn w)) (by simp; omega) (by
      simp only [eOut, eExtOut, consEquiv, snocEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, ofFn_stdWindowEquiv,
        ofFn_truncatedChainEquiv, List.ofFn_cons, List.ofFn_snoc, List.cons_append,
        List.append_assoc, List.nil_append])
  obtain ⟨hC1, hC2⟩ := split_truncatedChainEquiv_symm
    (eIn (((a₀', u', ja), (jb, w', b₀')), x')) a₀' b₀'
    (List.ofFn u' ++ ja :: (List.ofFn x' ++ jb :: List.ofFn w')) (by simp; omega) (by
      simp only [eIn, eExtIn, consEquiv, snocEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk,
        ofFn_stdWindowEquiv, List.ofFn_snoc, List.ofFn_cons, List.cons_append, List.append_assoc,
        List.nil_append])
  simp only [Uphys, SourceFactors.physicalTruncatedSymmetry,
    SourceFactors.physicalTruncatedSymmetrySplit, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [hR1, hC1]; simp only [Prod.map_apply, Equiv.refl_apply]
  rw [S.truncatedSymmetry_threePart_apply _ _ _ _ _ _ _ _ _ _ u u' x x' w w' hR2 hC2]
  simp only [SourceFactors.forwardLightconeLayer, A, eA, Fintype.sum_prod_type,
    Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.coe_fn_mk, Equiv.refl_symm, Equiv.refl_apply, Matrix.kroneckerMap_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  exact Finset.sum_congr₂ fun _ _ _ _ ↦ by ring

private lemma SourceFactors.mpo_conj_interior_local (S : SourceFactors U ρ) (pre k suf H : ℕ)
    (hO : (pre + 1) + k + (suf + 1) = H) (hL : pre + (k + 2) + suf = H)
    (hComp : (S.truncatedSymmetry (suf + pre)).IsUnitaryBetween)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    mpo U H * ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
          (ManyBody.chainWindow (pre + 1) (by omega)) O * (mpo U H)ᴴ =
      ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
          (ManyBody.chainWindow pre (by omega)) (S.forwardLightconeLayer k *
        ((1 : Matrix (Fin r[U] × Fin ℓ[U]) (Fin r[U] × Fin ℓ[U]) ℂ) ⊗ₖ O) *
        (S.forwardLightconeLayer k)ᴴ) := by classical
  let eExtIn :=
    (((Equiv.refl _).prodCongr ((Fin.appendEquiv suf pre).symm.prodCongr (Equiv.refl _))).trans
      ⟨fun ⟨jb, ⟨v, u⟩, ja⟩ ↦ ((u, ja), (jb, v)),
        fun ⟨⟨u, ja⟩, ⟨jb, v⟩⟩ ↦ (jb, (v, u), ja),
        fun _ ↦ rfl, fun _ ↦ rfl⟩).trans ((snocEquiv d pre).prodCongr (consEquiv d suf))
  let eOut := stdWindowEquiv d hL
  let eIn := (eExtIn.prodCongr (Equiv.refl _)).trans (stdWindowEquiv d hO)
  let eA : (((Fin pre → Fin d) × (Fin suf → Fin d)) × (Fin r[U] × Fin ℓ[U])) ≃
      (Fin ℓ[U] × (Fin (suf + pre) → Fin d) × Fin r[U]) :=
    (⟨fun ⟨⟨u, v⟩, ⟨t, s⟩⟩ ↦ (s, (v, u), t),
      fun ⟨s, ⟨v, u⟩, t⟩ ↦ ((u, v), (t, s)),
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ _).trans
      ((Equiv.refl _).prodCongr ((Fin.appendEquiv suf pre).prodCongr (Equiv.refl _)))
  let A := Matrix.reindex eA.symm (Equiv.refl _) (S.truncatedSymmetry (suf + pre))
  rw [placeAlong_chainWindow_eq_reindex hO eIn eExtIn (fun _ _ ↦ rfl) O,
    placeAlong_chainWindow_eq_stdWindowEquiv hL]
  refine conj_of_twoLayer (mpo U H) O (S.forwardLightconeLayer k) A eIn eOut
    ((hComp.reindex _ eA.symm (Equiv.refl _))).2 ?_
  rintro ⟨jb, vu', ja⟩ x' ⟨u, v⟩ y
  obtain ⟨⟨v', u'⟩, rfl⟩ := (Fin.appendEquiv suf pre).surjective vu'
  obtain ⟨⟨ia, x, ib⟩, rfl⟩ := (truncatedChainEquiv d k).surjective y
  have hcol : eIn ((jb, Fin.appendEquiv suf pre (v', u'), ja), x') =
      eOut ((u', v'), truncatedChainEquiv d k (ja, x', jb)) := List.ofFn_injective (by
    simp only [eIn, eOut, eExtIn, consEquiv, snocEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      ofFn_stdWindowEquiv, ofFn_truncatedChainEquiv, List.ofFn_snoc, List.ofFn_cons,
      List.cons_append, List.append_assoc, List.nil_append])
  rw [hcol, mpo_apply, mpoMatrixEntry, ofFn_stdWindowEquiv, ofFn_stdWindowEquiv,
    ofFn_truncatedChainEquiv, ofFn_truncatedChainEquiv]
  have htr : Matrix.trace (evalWord U
        (List.ofFn u ++ (ia :: (List.ofFn x ++ [ib])) ++ List.ofFn v)
        (List.ofFn u' ++ (ja :: (List.ofFn x' ++ [jb])) ++ List.ofFn v')) =
      Matrix.trace (U (ia, ja) * evalWord U (List.ofFn x) (List.ofFn x') * U (ib, jb) *
        evalWord U (List.ofFn (Fin.append v u)) (List.ofFn (Fin.append v' u'))) := by
    rw [evalWord_append U _ _ _ _ (by simp), evalWord_append U _ _ _ _ (by simp),
      evalWord_cons, evalWord_append U _ _ _ _ (by simp), evalWord_cons, evalWord_nil,
      Matrix.mul_one, List.ofFn_fin_append, List.ofFn_fin_append,
      evalWord_append U (List.ofFn v) (List.ofFn v') (List.ofFn u) (List.ofFn u') (by simp),
      Matrix.mul_assoc (evalWord U (List.ofFn u) (List.ofFn u')), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr, trace_two_marked_evalWord_eq_sourcePeriodic_sewing U S.X₁ S.Y₁ S.X₂ S.Y₂
    S.sourceCutM₁_eq S.sourceCutM₂_eq ia ja ib jb x x' (Fin.append v u) (Fin.append v' u')]
  simp only [SourceFactors.forwardLightconeLayer, A, eA, Fintype.sum_prod_type,
    Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Prod.map_apply, SourceFactors.truncatedSymmetry, truncatedSymmetryOfEndpoints,
    sourcePeriodicArcA]; rfl

/-- Forward interior action $U O U^\dagger$ with $\ge 1$ bulk buffer site at each end.
Source: arXiv:2502.20257, lines 2062--2099. -/
theorem IsMPUCanonicalFormII.physicalTruncatedSymmetry_conj_interior_eq_mpo
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (eL p k q eR H : ℕ)
    (hT : eL + (p + 1 + k + (1 + q) + 2) + eR = H)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    let S := sourceFactors U hU.ρ hU.ρ_posDef
    let Utrunc := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow eL (by omega))
      (S.physicalTruncatedSymmetry el er (p + 1 + k + (1 + q)))
    let Oemb := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow (eL + 1 + p + 1) (by omega)) O
    Utrunc * Oemb * Utruncᴴ = mpo U H * Oemb * (mpo U H)ᴴ := by
  intro S Utrunc Oemb; have hS := fun M ↦ hU.truncatedSymmetry_isUnitaryBetween hsimple M
  have hL : (eL + (p + 1)) + (k + 2) + ((q + 1) + eR) = H := by omega
  have hO' : ((eL + (p + 1)) + 1) + k + (((q + 1) + eR) + 1) = H := by omega
  have hNestO : ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
        (ManyBody.chainWindow (eL + (p + 1) + 1) (by omega)) O =
      ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow eL (by omega))
        (ManyBody.placeAlong (X := fun _ : Fin (p + 1 + k + (1 + q) + 2) ↦ Fin d)
          (ManyBody.chainWindow (p + 1 + 1) (by omega)) O) := by
    rw [ManyBody.placeAlong_placeAlong, ManyBody.chainWindow_trans_chainWindow]
    exact placeAlong_chainWindow_congr (eL + (p + 1) + 1) (eL + (p + 1 + 1)) (by omega) _ _ O
  dsimp only [Utrunc, Oemb]
  rw [placeAlong_chainWindow_congr (eL + 1 + p + 1) (eL + (p + 1) + 1)
      (by omega) (by omega) (by omega) O, hNestO,
    ← ManyBody.placeAlong_conjTranspose, ← ManyBody.placeAlong_mul, ← ManyBody.placeAlong_mul,
    S.physicalTruncatedSymmetry_conj_interior_local el er p k q (hS p) (hS q) O,
    ManyBody.placeAlong_placeAlong, ManyBody.chainWindow_trans_chainWindow, ← hNestO]
  exact (S.mpo_conj_interior_local (eL + (p + 1)) k ((q + 1) + eR) H hO' hL
    (hS (((q + 1) + eR) + (eL + (p + 1)))) O).symm

/-- Backward interior action $U^\dagger O U$ with $\ge 2$ bulk buffer sites at each end.
Source: arXiv:2502.20257, lines 2062--2099. -/
theorem IsMPUCanonicalFormII.physicalTruncatedSymmetry_conj_adjoint_interior_eq_mpo
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d) (eL p k q eR H : ℕ)
    (hT : eL + (p + 1 + (k + 2) + (1 + q) + 2) + eR = H)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    let S := sourceFactors U hU.ρ hU.ρ_posDef
    let Utrunc := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow eL (by omega))
      (S.physicalTruncatedSymmetry el er (p + 1 + (k + 2) + (1 + q)))
    let Oemb := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow (eL + 1 + p + 2) (by omega)) O
    Utruncᴴ * Oemb * Utrunc = (mpo U H)ᴴ * Oemb * mpo U H := by
  intro S Utrunc Oemb; have hl : ℓ[U] = d := by simpa using Fintype.card_congr el
  have hr : r[U] = d := by simpa using Fintype.card_congr er
  let Sadj := SourceFactors.physicalAdjoint hU hsimple S
    (hr.trans (Fintype.card_fin d).symm) (hl.trans (Fintype.card_fin d).symm)
  have hL : (eL + 1 + p + 1) + (k + 2) + (1 + q + 1 + eR) = H := by omega
  have hO' : ((eL + 1 + p + 1) + 1) + k + ((1 + q + 1 + eR) + 1) = H := by omega
  let Tadj := Fin r[MPOTensor.physicalAdjointTensor U] × Fin ℓ[MPOTensor.physicalAdjointTensor U]
  let Qloc := Sadj.forwardLightconeLayer k *
    ((1 : Matrix Tadj Tadj ℂ) ⊗ₖ O) * (Sadj.forwardLightconeLayer k)ᴴ
  have hBackLoc : (mpo U H)ᴴ * ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
        (ManyBody.chainWindow (eL + 1 + p + 1 + 1) (by omega)) O * mpo U H =
      ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
        (ManyBody.chainWindow (eL + 1 + p + 1) (by omega)) Qloc := by
    have h := Sadj.mpo_conj_interior_local (eL + 1 + p + 1) k (1 + q + 1 + eR) H hO' hL
      (physicalAdjoint_truncatedSymmetry_isUnitaryBetween hU hsimple hr hl _) O
    rw [show mpo (MPOTensor.physicalAdjointTensor U) H = (mpo U H)ᴴ from
      Matrix.ext fun σ τ ↦ mpo_physicalAdjointTensor U H σ τ,
      Matrix.conjTranspose_conjTranspose] at h; exact h
  dsimp only [Oemb]
  rw [placeAlong_chainWindow_congr (eL + 1 + p + 2) (eL + 1 + p + 1 + 1)
    (by omega) (by omega) (by omega) O]
  refine conj_adjoint_eq_of_conj_eq (U := Utrunc) (M := mpo U H)
    (O := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow (eL + 1 + p + 1 + 1) (by omega)) O)
    (Q := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow (eL + 1 + p + 1) (by omega)) Qloc) ?_ ?_ hBackLoc
    (hU.physicalTruncatedSymmetry_conj_interior_eq_mpo hsimple el er eL p (k + 2) q eR H hT Qloc)
  · simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (ManyBody.placeAlong_mem_unitaryGroup (X := fun _ : Fin H ↦ Fin d)
        (ManyBody.chainWindow eL (by omega))
        (S.physicalTruncatedSymmetry_mem_unitaryGroup el er _
          (hU.truncatedSymmetry_isUnitaryBetween hsimple _)))
  · simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (hU.isMPU.mpo_mem_unitaryGroup (by omega))

/-- Forward and backward interior local operator action for a finite-group MPU representation.
Source: arXiv:2502.20257, lines 1547 and 2062--2099. -/
theorem GroupFamily.IsRepresentation.physicalTruncatedSymmetry_conj_interior_eq_mpo
    {G : Type*} [Group G] [Finite G] (F : GroupFamily G (Fin d))
    (hF : F.IsRepresentation) (g : G) (hU : IsMPUCanonicalFormII (F.tensor g))
    (eL p k q eR H : ℕ)
    (hT : eL + (p + 1 + (k + 2) + (1 + q) + 2) + eR = H)
    (O : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    let hr := hF.sourceRanks_eq_physDim F g
    let S := sourceFactors (F.tensor g) hU.ρ hU.ρ_posDef
    let Utrunc := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow eL (by omega))
      (S.physicalTruncatedSymmetry (finCongr hr.2) (finCongr hr.1) (p + 1 + (k + 2) + (1 + q)))
    let Oemb := ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d)
      (ManyBody.chainWindow (eL + 1 + p + 2) (by omega)) O
    Utrunc * Oemb * Utruncᴴ = mpo (F.tensor g) H * Oemb * (mpo (F.tensor g) H)ᴴ ∧
      Utruncᴴ * Oemb * Utrunc = (mpo (F.tensor g) H)ᴴ * Oemb * mpo (F.tensor g) H := by
  intro hr S Utrunc Oemb
  refine ⟨?_, hU.physicalTruncatedSymmetry_conj_adjoint_interior_eq_mpo (hF.isSimple g)
    (finCongr hr.2) (finCongr hr.1) eL p k q eR H hT O⟩
  have hT' : eL + ((p + 1) + 1 + k + (1 + (q + 1)) + 2) + eR = H := by omega
  have hCast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h₁ : eL + (n₁ + 2) ≤ H)
      (h₂ : eL + (n₂ + 2) ≤ H),
      ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow eL h₁)
          (S.physicalTruncatedSymmetry (finCongr hr.2) (finCongr hr.1) n₁) =
        ManyBody.placeAlong (X := fun _ : Fin H ↦ Fin d) (ManyBody.chainWindow eL h₂)
          (S.physicalTruncatedSymmetry (finCongr hr.2) (finCongr hr.1) n₂) :=
    fun hn _ _ ↦ by subst hn; rfl
  dsimp only [Utrunc, Oemb]
  rw [hCast (n₁ := p + 1 + (k + 2) + (1 + q)) (n₂ := (p + 1) + 1 + k + (1 + (q + 1)))
      (by omega) (by omega) (by omega),
    placeAlong_chainWindow_congr (eL + 1 + p + 2) (eL + 1 + (p + 1) + 1)
      (by omega) (by omega) (by omega) O]
  exact hU.physicalTruncatedSymmetry_conj_interior_eq_mpo (hF.isSimple g)
    (finCongr hr.2) (finCongr hr.1) eL (p + 1) k (q + 1) eR H hT' O

end MPOTensor
