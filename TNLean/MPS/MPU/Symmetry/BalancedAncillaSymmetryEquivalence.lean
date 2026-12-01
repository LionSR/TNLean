/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Equivalence.EquivalenceIndex
import TNLean.MPS.MPU.Equivalence.PhysicalMatrixEquivalence
import TNLean.MPS.MPU.Symmetry.Phases.TimeReversalEquivalence
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationCaseEquivalence

/-!
# Unrestricted balanced-ancilla stabilized equivalence under symmetry

In arXiv:1703.09188, `def:equivalent-symmetry` (lines 1356--1366) defines symmetry equivalence of
MPUs via identity ancillas and blocking, whereas the coprime-pair convention (lines 706--724)
excludes the common ancilla `pa = pb = d` of `prop:U1-U2-equiv-ancillatrick` (lines 2210--2215).

This module defines `MPOTensor.BalancedAncillaEquivalentUnderSymmetry` (`pa * da = pb * db`),
proves equivalence-relation laws and identity-ancilla invariance, supplies coherent full-algebra
families for all three canonical actions (lines 965--973) — conjugation, adjunction
(`daggerSymmetryFamily`, `timeReversalSymmetryFamily`), and transposition
(`transposeSymmetryFamily`) — matching `EquivalentUnderPhysicalMatrixSymmetry` at `Q = I`, and
proves balanced-ancilla invariance of the MPU index, `σ⁽²⁾`, and conjugation phase invariants.

**Scope restriction (abstract symmetry transport):** For an arbitrary unspecified symmetry beyond
the three canonical global actions, `BalancedAncillaEquivalentUnderSymmetry` takes a coherent
`FiniteChainOperatorSymmetryFamily` as data (the ancilla embedding is non-surjective for `x > 1`).
See `docs/paper-gaps/mpu_symmetry_ancilla_transport.tex`.
-/

open scoped Matrix Kronecker BigOperators Matrix.Norms.Operator

namespace MPOTensor

variable {α β : Type*} {d da db dc D Da Db Dc : ℕ}

/-! ### Private symmetry, ancilla, blocking, and strict-path helpers -/

private theorem symmetry_eq {γ : Type*} (S T : FiniteChainOperatorSymmetry γ)
    (hA : S.applicable = T.applicable) (hf : ∀ N (X : Matrix (Fin N → γ) (Fin N → γ) ℂ),
      S.action X = T.action X) : S = T := by
  rcases S with ⟨A, f⟩; rcases T with ⟨B, g⟩; cases hA
  have : @f = @g := funext fun N ↦ funext (hf N); cases this; rfl

private theorem matrix_reindex_comp {a b c : Type*} (e₁ : a ≃ b) (e₂ : b ≃ c)
    (X : Matrix a a ℂ) : Matrix.reindex e₂ e₂ (Matrix.reindex e₁ e₁ X) =
      Matrix.reindex (e₁.trans e₂) (e₁.trans e₂) X := by
  ext i j; simp [Matrix.reindex_apply]

private theorem symmetry_reindex_refl {γ : Type*} (S : FiniteChainOperatorSymmetry γ) :
    S.reindex (Equiv.refl γ) = S :=
  symmetry_eq _ _ rfl fun _ _ ↦ by
    ext σ τ; simp [FiniteChainOperatorSymmetry.reindex, reindexPhysicalConfigEquiv]

private theorem symmetry_at_block_reindex_finCongr (S : FiniteChainOperatorSymmetryFamily)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (k : ℕ) :
    ((S.at m₂).block k).reindex (Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr hm)) =
      (S.at m₁).block k := by
  subst hm
  rw [show Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr (rfl : m₁ = m₁)) = Equiv.refl _ from
    Equiv.ext fun _ ↦ funext fun _ ↦ rfl, symmetry_reindex_refl]

private theorem action_conj_eq_of_equiv {M₁ M₂ : ℕ} {γ : Type*}
    (S : FiniteChainOperatorSymmetry α) (hlen : M₁ = M₂) (e₁ : γ ≃ (Fin M₁ → α))
    (e₂ : γ ≃ (Fin M₂ → α))
    (hcomp : e₂ = e₁.trans (Equiv.arrowCongr (finCongr hlen) (Equiv.refl α)))
    (X : Matrix γ γ ℂ) :
    Matrix.reindex e₂.symm e₂.symm (S.action (Matrix.reindex e₂ e₂ X)) =
      Matrix.reindex e₁.symm e₁.symm (S.action (Matrix.reindex e₁ e₁ X)) := by
  subst hlen; have : e₂ = e₁ := hcomp.trans (Equiv.ext fun _ ↦ funext fun _ ↦ rfl)
  subst this; rfl

private theorem symmetry_block_block_reindex_nestedBlockEquiv
    (S : FiniteChainOperatorSymmetry α) {p k₁ k₂ : ℕ} (h : p = k₁ * k₂) :
    ((S.block k₁).block k₂).reindex (MPSTensor.nestedBlockEquiv α h) = S.block p := by
  refine symmetry_eq _ _ (Set.ext fun N ↦ ?_) fun N X ↦ ?_
  · change (N * k₂) * k₁ ∈ S.applicable ↔ N * p ∈ S.applicable
    rw [h, mul_assoc, mul_comm k₂ k₁]
  have hlen : N * p = (N * k₂) * k₁ := by rw [h, mul_assoc, mul_comm k₂ k₁]
  let e₁ := Kraus.blockConfigEquiv α (N * k₂) k₁
  let e₂ := Kraus.blockConfigEquiv (Fin k₁ → α) N k₂
  let e₃ := reindexPhysicalConfigEquiv N (MPSTensor.nestedBlockEquiv α h)
  have hcomp : (e₃.trans e₂).trans e₁ = (Kraus.blockConfigEquiv α N p).trans
      (Equiv.arrowCongr (finCongr hlen) (Equiv.refl α)) := by
    ext σ idx; obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨n, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    have hbc (f : Fin (k₂ * k₁) → α) j r : (Kraus.blockConfigEquiv α k₂ k₁).symm f j r =
        f (finProdFinEquiv (j, r)) := by
      simpa using (Kraus.blockConfigEquiv_apply (ι := α) k₂ k₁
        ((Kraus.blockConfigEquiv α k₂ k₁).symm f) (finProdFinEquiv (j, r))).symm
    have hc : Fin.cast hlen.symm (finProdFinEquiv (finProdFinEquiv (n, j), r)) =
        finProdFinEquiv (n, Fin.cast (h.trans (Nat.mul_comm k₁ k₂)).symm
          (finProdFinEquiv (j, r))) := Fin.ext (by simp [finProdFinEquiv, h]; ring)
    simp [e₁, e₂, e₃, Kraus.blockConfigEquiv_apply, reindexPhysicalConfigEquiv,
      MPSTensor.nestedBlockEquiv, hbc, hc]
  dsimp only [FiniteChainOperatorSymmetry.reindex, FiniteChainOperatorSymmetry.block]
  rw [matrix_reindex_comp e₃ e₂, matrix_reindex_comp (e₃.trans e₂) e₁,
    matrix_reindex_comp e₂.symm e₃.symm, matrix_reindex_comp e₁.symm]
  exact action_conj_eq_of_equiv S hlen _ _ hcomp X

private theorem symmetry_block_one_eq_reindex (S : FiniteChainOperatorSymmetry α) :
    S.block 1 = S.reindex (Equiv.funUnique (Fin 1) α) :=
  symmetry_eq _ _ (by ext N; simp [FiniteChainOperatorSymmetry.block,
      FiniteChainOperatorSymmetry.reindex]) fun N X ↦
    action_conj_eq_of_equiv S (Nat.mul_one N).symm _ _ (by
      ext σ idx; obtain ⟨⟨n, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [Kraus.blockConfigEquiv_apply, reindexPhysicalConfigEquiv,
        show Fin.cast (Nat.mul_one N) (finProdFinEquiv (n, (0 : Fin 1))) = n from
          Fin.ext (by simp [finProdFinEquiv])]) X

private theorem isMPU_tensorPhysicalId_iff {U : MPOTensor d D} {m : ℕ} (hm : 0 < m) :
    IsMPU (tensorPhysicalId U m) ↔ IsMPU U := by
  refine ⟨fun hU N hN ↦ ?_, fun hU ↦ hU.tensorPhysicalId m hm⟩
  have hk := Matrix.reindex_mem_unitaryGroup (finTupleProdEquiv N d m) _
    (mpo_tensorPhysicalId U m N ▸ hU N hN)
  rw [matrix_reindex_comp, Equiv.symm_trans_self, show Matrix.reindex (Equiv.refl _) (Equiv.refl _)
    (mpo U N ⊗ₖ (1 : Matrix (Fin N → Fin m) _ ℂ)) = mpo U N ⊗ₖ 1 from by ext i j; rfl,
    Matrix.mem_unitaryGroup_iff] at hk
  rw [Matrix.mem_unitaryGroup_iff]; simp only [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at hk ⊢
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one] at hk; ext σ τ
  simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using
    congrFun (congrFun hk (σ, fun _ ↦ ⟨0, hm⟩)) (τ, fun _ ↦ ⟨0, hm⟩)

private theorem tensorPhysicalId_tensorPhysicalId (U : MPOTensor d D) (p q : ℕ) :
    tensorPhysicalId (tensorPhysicalId U p) q =
      reindexPhysical (finCongr (Nat.mul_assoc d p q)) (tensorPhysicalId U (p * q)) := by
  funext ⟨ia, jb⟩; obtain ⟨⟨ia', b⟩, rfl⟩ := finProdFinEquiv.surjective ia
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective ia'
  obtain ⟨⟨jb', b'⟩, rfl⟩ := finProdFinEquiv.surjective jb
  obtain ⟨⟨j, a'⟩, rfl⟩ := finProdFinEquiv.surjective jb'
  have hc (x : Fin d) (y : Fin p) (z : Fin q) :
      Fin.cast (Nat.mul_assoc d p q) (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
        finProdFinEquiv (x, finProdFinEquiv (y, z)) := Fin.ext (by simp [finProdFinEquiv]; ring)
  simp only [tensorPhysicalId, reindexPhysical, finCongr_apply, hc]
  by_cases hb : b = b' <;> by_cases ha : a = a' <;> simp [hb, ha]

private theorem tensorPhysicalId_congr_right (U : MPOTensor d D) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) : tensorPhysicalId U m₁ =
      reindexPhysical (finCongr (congrArg (d * ·) h)) (tensorPhysicalId U m₂) := by
  subst h; funext ⟨i, j⟩; simp [reindexPhysical]

private theorem reindexPhysical_blockOp {α' β' : Type*} {E : ℕ} (e : α' ≃ β')
    (W : MPTensor (β' × β') (Fin E)) (k : ℕ) : (reindexPhysical e W).blockOp k =
      reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin k)) e) (W.blockOp k) := by
  funext ⟨σ, τ⟩
  simp only [reindexPhysical, blockOp_apply_eq_evalWord, evalWord_reindexPhysical, List.map_ofFn]
  rfl

private theorem padBond_blockOp {E E' : ℕ} (W : MPTensor (α × α) (Fin E)) (h : E ≤ E')
    {k : ℕ} (hk : 0 < k) : (padBond W E' h).blockOp k = padBond (W.blockOp k) E' h := by
  funext ⟨σ, τ⟩; simp only [blockOp_apply_eq_evalWord, padBond]
  exact evalWord_padBond W h (List.ofFn σ) (List.ofFn τ) fun hnil ↦ by
    have := congrArg List.length hnil; simp at this; omega

private theorem isMPUCanonicalForm_of_bond_zero {γ : Type*} [Fintype γ]
    (A : MPTensor γ (Fin 0)) : MPTensor.IsMPUCanonicalForm A :=
  ⟨{ r := 0, dim := Fin.elim0, dim_pos := fun k ↦ Fin.elim0 k, weights := Fin.elim0,
     weights_ne_zero := fun k ↦ Fin.elim0 k, blocks := fun k ↦ Fin.elim0 k,
     ambient_coisometry := 0, coisometric := by ext i; exact Fin.elim0 i,
     reconstruct := fun _ ↦ by ext i; exact Fin.elim0 i,
     blocks_canonical := fun k ↦ Fin.elim0 k, total_dim_eq := by simp }⟩

private theorem nonempty_of_isMPUCanonicalForm {γ : Type*} [Fintype γ] {E : ℕ} [NeZero E]
    {A : MPTensor γ (Fin E)} (hA : MPTensor.IsMPUCanonicalForm A) : Nonempty γ := by
  obtain ⟨data⟩ := hA; by_contra hempty; have : IsEmpty γ := not_nonempty_iff.mp hempty
  have hr : 0 < data.r := by
    by_contra h0; exact NeZero.ne E (data.total_dim_eq.symm.trans (Finset.sum_eq_zero fun k _ ↦
      absurd (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt k.isLt)) h0))
  have hrad := (data.blocks_canonical ⟨0, hr⟩).spectral_radius_one
  rw [show Kraus.transferMap (data.blocks ⟨0, hr⟩) = 0 from by ext X a b; simp,
    map_zero, spectrum.spectralRadius_zero] at hrad; exact zero_ne_one hrad

private theorem isMPUCanonicalForm_tensorPhysicalId_of_pos {U : MPOTensor d D} (hU : IsMPU U)
    (hcf : MPTensor.IsMPUCanonicalForm U) {p : ℕ} (hp : 0 < p) :
    MPTensor.IsMPUCanonicalForm (tensorPhysicalId U p) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD; · exact isMPUCanonicalForm_of_bond_zero _
  have : NeZero D := ⟨hD.ne'⟩; have : NeZero d := ⟨(Fin.pos_iff_nonempty.mpr
    ⟨(Classical.choice (nonempty_of_isMPUCanonicalForm hcf)).1⟩).ne'⟩
  exact hU.isMPUCanonicalForm_tensorPhysicalId hcf hp

private theorem isMPUCanonicalForm_blockOp_of_pos [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (hcf : MPTensor.IsMPUCanonicalForm U)
    {k : ℕ} (hk : 0 < k) : MPTensor.IsMPUCanonicalForm (U.blockOp k) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD; · exact isMPUCanonicalForm_of_bond_zero _
  have : NeZero D := ⟨hD.ne'⟩
  have : Nonempty α := ⟨(Classical.choice (nonempty_of_isMPUCanonicalForm hcf)).1⟩
  exact hU.isMPUCanonicalForm_blockOp hcf hk

private theorem evalWord_diagLift {γ : Type*} [DecidableEq γ] {E : ℕ} (f : α → β)
    (g : α → γ) (U : MPTensor (α × α) (Fin E)) (V : MPTensor (β × β) (Fin E))
    (hU : ∀ i j, U (i, j) = if g i = g j then V (f i, f j) else 0) (is js : List α) :
    evalWord U is js = if is.length = js.length ∧ is.map g = js.map g then
      evalWord V (is.map f) (js.map f) else 0 := by
  induction is generalizing js with
  | nil => cases js <;> simp [evalWord]
  | cons i is ih => cases js with
    | nil => simp [evalWord]
    | cons j js => by_cases h : g i = g j <;> simp [evalWord, hU, h, ih]

private def blockedTensorPhysicalId {k m E : ℕ}
    (W : MPTensor ((Fin k → Fin m) × (Fin k → Fin m)) (Fin E)) (q : ℕ) :
    MPTensor ((Fin k → Fin (m * q)) × (Fin k → Fin (m * q))) (Fin E) :=
  fun (σ, τ) ↦ if (fun r ↦ (σ r).modNat) = (fun r ↦ (τ r).modNat) then
    W (fun r ↦ (σ r).divNat, fun r ↦ (τ r).divNat) else 0

private theorem blockedTensorPhysicalId_eq_reindex {k m E : ℕ}
    (W : MPTensor ((Fin k → Fin m) × (Fin k → Fin m)) (Fin E)) (q : ℕ) :
    let e₁ : (Fin k → Fin m) ≃ Fin (m ^ k) := Fintype.equivFinOfCardEq (by simp)
    let e : (Fin k → Fin (m * q)) ≃ Fin (m ^ k * q ^ k) :=
      ((Equiv.arrowCongr (Equiv.refl (Fin k)) finProdFinEquiv.symm).trans
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ Fin m) (fun _ ↦ Fin q))).trans
        ((Equiv.prodCongr e₁ (Fintype.equivFinOfCardEq (by simp))).trans finProdFinEquiv)
    blockedTensorPhysicalId W q =
      reindexPhysical e (tensorPhysicalId (reindexPhysical e₁.symm W) (q ^ k)) := by
  intro e₁ e; funext ⟨σ, τ⟩
  have h1 (f : Fin k → Fin (m * q)) : (e f).divNat = e₁ (fun r ↦ (f r).divNat) := by
    change (finProdFinEquiv _).divNat = _; simp
  have h2 (f : Fin k → Fin (m * q)) :
      (e f).modNat = (Fintype.equivFinOfCardEq (by simp)) (fun r ↦ (f r).modNat) := by
    change (finProdFinEquiv _).modNat = _; simp
  simp only [blockedTensorPhysicalId, reindexPhysical, tensorPhysicalId, h1, h2,
    Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]

private theorem blockedTensorPhysicalId_blockOp {k m E : ℕ} (U : MPOTensor m E) (q : ℕ) :
    blockedTensorPhysicalId (U.blockOp k) q = (tensorPhysicalId U q).blockOp k := by
  funext ⟨σ, τ⟩
  rw [blockOp_apply_eq_evalWord, evalWord_diagLift Fin.divNat Fin.modNat (tensorPhysicalId U q) U
    (fun _ _ ↦ rfl)]
  simp only [blockedTensorPhysicalId, blockOp_apply_eq_evalWord, List.length_ofFn, true_and,
    List.map_ofFn, List.ofFn_inj]; rfl

private theorem blockedTensorPhysicalId_reindex_finCongr {k m₁ m₂ q E : ℕ} (hm : m₁ = m₂)
    (X : MPTensor ((Fin k → Fin m₁) × (Fin k → Fin m₁)) (Fin E)) :
    blockedTensorPhysicalId (reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin k))
      (finCongr hm)).symm X) q = reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin k))
      (finCongr (congrArg (· * q) hm))).symm (blockedTensorPhysicalId X q) := by
  subst hm; funext ⟨σ, τ⟩; simp [blockedTensorPhysicalId, reindexPhysical]

private theorem reindex_mpo_blockedTensorPhysicalId {k m E : ℕ}
    (W : MPTensor ((Fin k → Fin m) × (Fin k → Fin m)) (Fin E)) (q N : ℕ) :
    Matrix.reindex (Kraus.blockConfigEquiv (Fin (m * q)) N k)
        (Kraus.blockConfigEquiv (Fin (m * q)) N k) (mpo (blockedTensorPhysicalId W q) N) =
      tensorPhysicalIdOperator (Matrix.reindex (Kraus.blockConfigEquiv (Fin m) N k)
        (Kraus.blockConfigEquiv (Fin m) N k) (mpo W N)) q := by
  ext σ τ; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPhysicalIdOperator,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mpo_apply, mpoMatrixEntry]
  rw [evalWord_diagLift (fun f : Fin k → Fin (m * q) ↦ fun r ↦ (f r).divNat)
    (fun f : Fin k → Fin (m * q) ↦ fun r ↦ (f r).modNat) (blockedTensorPhysicalId W q) W
    (fun _ _ ↦ rfl)]
  have hmap {γ : Type} (g : Fin (m * q) → γ) (f : Fin (N * k) → Fin (m * q)) :
      (fun n r ↦ g ((Kraus.blockConfigEquiv (Fin (m * q)) N k).symm f n r)) =
        (Kraus.blockConfigEquiv γ N k).symm (g ∘ f) := by
    funext n r; simp [Kraus.blockConfigEquiv]
  simp only [List.length_ofFn, true_and, List.map_ofFn, List.ofFn_inj, Function.comp_def,
    hmap Fin.modNat, hmap Fin.divNat, Equiv.apply_eq_iff_eq, finTupleProdEquiv, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.arrowProdEquivProdArrow_apply]
  by_cases h : (fun x ↦ (σ x).modNat) = (fun x ↦ (τ x).modNat) <;> simp [h]

private theorem isInvariantUnderSymmetry_blockedTensorPhysicalId
    (S : FiniteChainOperatorSymmetryFamily) {k m E : ℕ}
    {W : MPTensor ((Fin k → Fin m) × (Fin k → Fin m)) (Fin E)}
    (hW : IsInvariantUnderSymmetry ((S.at m).block k) W) (q : ℕ) :
    IsInvariantUnderSymmetry ((S.at (m * q)).block k) (blockedTensorPhysicalId W q) := by
  intro N hN; let e := Kraus.blockConfigEquiv (Fin m) N k
  let e' := Kraus.blockConfigEquiv (Fin (m * q)) N k
  have hWN : S.action (Matrix.reindex e e (mpo W N)) = Matrix.reindex e e (mpo W N) := by
    have h1 : Matrix.reindex e e (Matrix.reindex e.symm e.symm _) = _ :=
      congrArg (Matrix.reindex e e) (hW hN)
    rwa [matrix_reindex_comp, Equiv.symm_trans_self] at h1
  rw [FiniteChainOperatorSymmetry.block_action]
  change Matrix.reindex e'.symm e'.symm (S.action (Matrix.reindex e' e' _)) = _
  rw [reindex_mpo_blockedTensorPhysicalId,
    ← S.tensorPhysicalId_semiconj m q (N * k) (Matrix.reindex e e (mpo W N))]
  dsimp only; rw [hWN, ← reindex_mpo_blockedTensorPhysicalId, matrix_reindex_comp,
    Equiv.self_trans_symm]; rfl

private theorem strictlyEquivalentUnderSymmetry_eq_congr [Fintype α] [Fintype β] [DecidableEq β]
    {T T' : FiniteChainOperatorSymmetry β} {U U' : MPTensor (α × α) (Fin Da)}
    {V V' : MPTensor (β × β) (Fin Db)} {e e' : α ≃ β} (hT : T = T') (hU : U = U')
    (hV : V = V') (he : e = e') (h : StrictlyEquivalentUnderSymmetry T U V e) :
    StrictlyEquivalentUnderSymmetry T' U' V' e' := by subst hT hU hV he; exact h

private theorem strictlyEquivalentUnderSymmetry_trans [Fintype α] [DecidableEq α]
    {T : FiniteChainOperatorSymmetry α} (hpos : ∀ N ∈ T.applicable, 0 < N)
    {U : MPTensor (α × α) (Fin Da)} {V : MPTensor (α × α) (Fin Db)}
    {W : MPTensor (α × α) (Fin Dc)}
    (h₁ : StrictlyEquivalentUnderSymmetry T U V (Equiv.refl α))
    (h₂ : StrictlyEquivalentUnderSymmetry T V W (Equiv.refl α)) :
    StrictlyEquivalentUnderSymmetry T U W (Equiv.refl α) := by
  obtain ⟨hUcf, -, D₁', ha₁, _, hpath₁⟩ := h₁
  obtain ⟨-, hWcf, D₂', _, hc₂, hpath₂⟩ := h₂
  let D' := max D₁' D₂'
  have lift {E : ℕ} (hE : E ≤ D') {X Y : MPTensor (α × α) (Fin E)}
      (hJ : JoinedIn {Z | IsMPU Z ∧ IsInvariantUnderSymmetry T Z} X Y) :
      JoinedIn {Z | IsMPU Z ∧ IsInvariantUnderSymmetry T Z} (padBond X D' hE) (padBond Y D' hE) :=
    (hJ.map (continuous_padBond D' hE).continuousOn).mono <| by
      rintro _ ⟨Z, hZ, rfl⟩; refine ⟨hZ.1.padBond D' hE, fun N hN ↦ ?_⟩
      have : NeZero N := ⟨(hpos N hN).ne'⟩; rw [mpo_padBond Z hE N]; exact hZ.2 hN
  have hJ₁ := lift (le_max_left D₁' D₂') hpath₁
  have hJ₂ := lift (le_max_right D₁' D₂') hpath₂
  have hre {E : ℕ} (Z : MPTensor (α × α) (Fin E)) :
      reindexPhysical (Equiv.refl α).symm Z = Z := rfl
  simp only [hre, padBond_padBond] at hJ₁ hJ₂
  exact ⟨hUcf, hWcf, D', le_trans ha₁ (le_max_left _ _), le_trans hc₂ (le_max_right _ _),
    hJ₁.trans hJ₂⟩

private theorem strictlyEquivalentUnderSymmetry_lift_ancilla_block
    {S : FiniteChainOperatorSymmetryFamily} {k₁ k₂ k pa pb q M : ℕ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (hpa : 0 < pa) (hpb : 0 < pb) (hq : 0 < q) (hk : k = k₁ * k₂)
    (hphys : pa * da = pb * db) (hM : M = db * pb * q) {U : MPOTensor da Da} {V : MPOTensor db Db}
    (hU : IsMPU U) (hV : IsMPU V) (h : StrictlyEquivalentUnderSymmetry ((S.at (db * pb)).block k₁)
      ((tensorPhysicalId U pa).blockOp k₁) ((tensorPhysicalId V pb).blockOp k₁)
      (blockedAncillaEquiv k₁ hphys)) : StrictlyEquivalentUnderSymmetry ((S.at M).block k)
      (reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin k))
        (finCongr (show M = da * (pa * q) by rw [hM, Nat.mul_comm db pb, ← hphys]; ring)))
        ((tensorPhysicalId U (pa * q)).blockOp k))
      (reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin k))
        (finCongr (show M = db * (pb * q) by rw [hM, Nat.mul_assoc])))
        ((tensorPhysicalId V (pb * q)).blockOp k)) (Equiv.refl _) := by
  have hm : da * pa = db * pb := by rw [Nat.mul_comm da pa, Nat.mul_comm db pb, hphys]
  obtain ⟨hUcf, hVcf, D', ha, hb, hpath⟩ := h
  have hcfLift {d' E p : ℕ} {X : MPOTensor d' E} (hX : IsMPU X) (hp : 0 < p)
      (hcf : MPTensor.IsMPUCanonicalForm ((tensorPhysicalId X p).blockOp k₁)) :
      MPTensor.IsMPUCanonicalForm
        (((tensorPhysicalId (tensorPhysicalId X p) q).blockOp k₁).blockOp k₂) :=
    isMPUCanonicalForm_blockOp_of_pos (((hX.tensorPhysicalId _ hp).tensorPhysicalId q hq).blockOp
      k₁ hk₁) (by
        rw [← blockedTensorPhysicalId_blockOp, blockedTensorPhysicalId_eq_reindex]
        exact (MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr _ _)).2
          (isMPUCanonicalForm_tensorPhysicalId_of_pos
            (((hX.tensorPhysicalId _ hp).blockOp k₁ hk₁).reindexPhysical _)
            ((MPTensor.isMPUCanonicalForm_reindexPhysical_iff (Equiv.prodCongr _ _)).2 hcf)
            (pow_pos hq k₁))) hk₂
  have hcont : Continuous (fun W : MPTensor ((Fin k₁ → Fin (db * pb)) ×
      (Fin k₁ → Fin (db * pb))) (Fin D') ↦ (blockedTensorPhysicalId W q).blockOp k₂) :=
    (MPTensor.continuous_blockOp k₂).comp <| continuous_pi fun ⟨σ, τ⟩ ↦ by
      by_cases hmod : (fun r ↦ (σ r).modNat) = (fun r ↦ (τ r).modNat) <;>
        simp only [blockedTensorPhysicalId, hmod, ite_true, ite_false]
      · exact continuous_apply _
      · exact continuous_const
  have hpad {m E : ℕ} (X : MPTensor ((Fin k₁ → Fin m) × (Fin k₁ → Fin m)) (Fin E))
      (hle : E ≤ D') : blockedTensorPhysicalId (padBond X D' hle) q =
        padBond (blockedTensorPhysicalId X q) D' hle := by
    funext ⟨σ, τ⟩; by_cases hmod : (fun r ↦ (σ r).modNat) = (fun r ↦ (τ r).modNat) <;>
      simp [blockedTensorPhysicalId, padBond, hmod]
  have hJ := (hpath.map hcont.continuousOn).mono (V := {W | IsMPU W ∧
      IsInvariantUnderSymmetry (((S.at (db * pb * q)).block k₁).block k₂) W}) <| by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨(blockedTensorPhysicalId_eq_reindex W q ▸ ((hW.1.reindexPhysical _).tensorPhysicalId
      (q ^ k₁) (pow_pos hq k₁)).reindexPhysical _).blockOp k₂ hk₂,
      (isInvariantUnderSymmetry_blockedTensorPhysicalId S hW.2 q).blockOp _⟩
  change JoinedIn _ ((blockedTensorPhysicalId (reindexPhysical (Equiv.arrowCongr (Equiv.refl _)
    (finCongr hm)).symm _) q).blockOp k₂) _ at hJ
  rw [blockedTensorPhysicalId_reindex_finCongr hm, hpad, hpad, blockedTensorPhysicalId_blockOp,
    blockedTensorPhysicalId_blockOp, reindexPhysical_blockOp, padBond_blockOp _ _ hk₂,
    padBond_blockOp _ _ hk₂] at hJ
  have h2 : StrictlyEquivalentUnderSymmetry (((S.at (db * pb * q)).block k₁).block k₂)
      (((tensorPhysicalId (tensorPhysicalId U pa) q).blockOp k₁).blockOp k₂)
      (((tensorPhysicalId (tensorPhysicalId V pb) q).blockOp k₁).blockOp k₂)
      (Equiv.arrowCongr (Equiv.refl (Fin k₂)) (Equiv.arrowCongr (Equiv.refl (Fin k₁))
        (finCongr (congrArg (· * q) hm)))) :=
    ⟨hcfLift hU hpa hUcf, hcfLift hV hpb hVcf, D', ha, hb, hJ⟩
  have h3 := h2.reindexPhysical (MPSTensor.nestedBlockEquiv (Fin (da * pa * q)) hk)
    (MPSTensor.nestedBlockEquiv (Fin (db * pb * q)) hk)
  rw [reindexPhysical_nestedBlockEquiv_blockOp_blockOp,
    reindexPhysical_nestedBlockEquiv_blockOp_blockOp,
    symmetry_block_block_reindex_nestedBlockEquiv] at h3
  let eL := Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr (hM.trans (congrArg (· * q) hm.symm)))
  let eR := Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr hM)
  refine strictlyEquivalentUnderSymmetry_eq_congr
    (symmetry_at_block_reindex_finCongr S hM k) ?_ ?_ ?_ (h3.reindexPhysical eL eR)
  · rw [tensorPhysicalId_tensorPhysicalId, reindexPhysical_blockOp]; funext ⟨σ, τ⟩
    simp [reindexPhysical, eL]
  · rw [tensorPhysicalId_tensorPhysicalId, reindexPhysical_blockOp]; funext ⟨σ, τ⟩
    simp [reindexPhysical, eR]
  · ext σ i; have hp : ∀ x : Fin (k₂ * k₁), finProdFinEquiv (x.divNat, x.modNat) = x :=
      finProdFinEquiv.apply_symm_apply
    simp [eL, eR, MPSTensor.nestedBlockEquiv, Kraus.blockConfigEquiv, hp]

/-! ### Unrestricted balanced-ancilla stabilized equivalence -/

/-- Two MPU tensors are **balanced-ancilla equivalent** under a coherent symmetry family `S` when
arbitrary positive balanced identity ancillas `pa, pb > 0` with `pa * da = pb * db` and a common
blocking length `k > 0` make their blocked stabilized tensors strictly equivalent under `S`.
Source: arXiv:1703.09188, Definition `def:equivalent-symmetry` (lines 1356--1366) and
Proposition `prop:U1-U2-equiv-ancillatrick` (lines 2210--2215). -/
def BalancedAncillaEquivalentUnderSymmetry (S : FiniteChainOperatorSymmetryFamily)
    (U : MPOTensor da Da) (V : MPOTensor db Db) : Prop :=
  IsMPU U ∧ IsMPU V ∧
    ∃ k pa pb : ℕ, 0 < k ∧ 0 < pa ∧ 0 < pb ∧ ∃ hphys : pa * da = pb * db,
      StrictlyEquivalentUnderSymmetry ((S.at (db * pb)).block k)
        ((tensorPhysicalId U pa).blockOp k) ((tensorPhysicalId V pb).blockOp k)
        (blockedAncillaEquiv k hphys)

/-- Minimal coprime-pair equivalence implies unrestricted balanced-ancilla equivalence.
Source: arXiv:1703.09188, lines 706--724 and 1356--1366. -/
lemma EquivalentUnderSymmetry.toBalancedAncilla {S : FiniteChainOperatorSymmetryFamily}
    {U : MPOTensor da Da} {V : MPOTensor db Db} (h : EquivalentUnderSymmetry S U V) :
    BalancedAncillaEquivalentUnderSymmetry S U V := by
  obtain ⟨hU, hV, k, pa, pb, hk, hpa, hpb, -, hphys, hstrict⟩ := h
  exact ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hphys, hstrict⟩

/-- Restricting applicable chain lengths while keeping the operator action unchanged preserves
balanced-ancilla equivalence. Source: arXiv:1703.09188, lines 1356--1366. -/
lemma BalancedAncillaEquivalentUnderSymmetry.mono_applicable
    {S₁ S₂ : FiniteChainOperatorSymmetryFamily} (hsub : S₂.applicable ⊆ S₁.applicable)
    (hact : ∀ {m N : ℕ} (X : Matrix (Fin N → Fin m) (Fin N → Fin m) ℂ),
      S₁.action X = S₂.action X) {U : MPOTensor da Da} {V : MPOTensor db Db}
    (h : BalancedAncillaEquivalentUnderSymmetry S₁ U V) :
    BalancedAncillaEquivalentUnderSymmetry S₂ U V := by
  obtain ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hphys, hUcf, hVcf, D', ha, hb, hpath⟩ := h
  refine ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hphys, hUcf, hVcf, D', ha, hb,
    hpath.mono fun W hW ↦ ⟨hW.1, fun N hN ↦ ?_⟩⟩
  simpa [FiniteChainOperatorSymmetry.block_action, FiniteChainOperatorSymmetryFamily.at, hact]
    using hW.2 (hsub hN)

/-- **Reflexivity** of balanced-ancilla equivalence on canonical-form `S`-invariant MPUs.
Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem BalancedAncillaEquivalentUnderSymmetry.refl (S : FiniteChainOperatorSymmetryFamily)
    {U : MPOTensor d D} (hU : IsMPU U) (hcf : MPTensor.IsMPUCanonicalForm U)
    (hinv : IsInvariantUnderSymmetry (S.at d) U) :
    BalancedAncillaEquivalentUnderSymmetry S U U := by
  have hcf1 := isMPUCanonicalForm_blockOp_of_pos (hU.tensorPhysicalId 1 Nat.one_pos)
    (isMPUCanonicalForm_tensorPhysicalId_of_pos hU hcf Nat.one_pos) Nat.one_pos
  refine ⟨hU, hU, 1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos, rfl,
    strictlyEquivalentUnderSymmetry_eq_congr rfl rfl rfl (Equiv.ext fun _ ↦ funext fun _ ↦ rfl)
      (StrictlyEquivalentUnderSymmetry.of_fixedBond (Equiv.refl _) hcf1 hcf1
        (JoinedIn.refl ⟨(hU.tensorPhysicalId 1 Nat.one_pos).blockOp 1 Nat.one_pos,
          (hinv.tensorPhysicalId S 1).blockOp 1⟩))⟩

/-- **Symmetry** of balanced-ancilla equivalence under any coherent symmetry family.
Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem BalancedAncillaEquivalentUnderSymmetry.symm {S : FiniteChainOperatorSymmetryFamily}
    {U : MPOTensor da Da} {V : MPOTensor db Db}
    (h : BalancedAncillaEquivalentUnderSymmetry S U V) :
    BalancedAncillaEquivalentUnderSymmetry S V U := by
  obtain ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hphys, hUcf, hVcf, D', ha, hb, ⟨γ, hγ⟩⟩ := h
  refine ⟨hV, hU, k, pb, pa, hk, hpb, hpa, hphys.symm,
    strictlyEquivalentUnderSymmetry_eq_congr
      (symmetry_at_block_reindex_finCongr S (by rw [Nat.mul_comm da, Nat.mul_comm db, hphys]) k)
      rfl rfl (Equiv.ext fun _ ↦ funext fun _ ↦ rfl) ⟨hVcf, hUcf, D', hb, ha,
        ⟨(γ.symm.map (f := MPOTensor.reindexPhysical (blockedAncillaEquiv k hphys))
            (continuous_pi fun _ ↦ continuous_apply _)).cast rfl
            (reindexPhysical_symm_reindexPhysical _ _).symm, fun t ↦
          ⟨(hγ (unitInterval.symm t)).1.reindexPhysical _,
            (hγ (unitInterval.symm t)).2.reindex _⟩⟩⟩⟩

/-- **Transitivity** of balanced-ancilla equivalence when applicable lengths are positive,
composing `(k₁, pa, pb₁)` and `(k₂, pb₂, pc)` into `(k₁ * k₂, pa * pb₂, pc * pb₁)`.
Source: arXiv:1703.09188, Definition `def:equivalent-symmetry`, lines 1356--1366. -/
theorem BalancedAncillaEquivalentUnderSymmetry.trans {S : FiniteChainOperatorSymmetryFamily}
    (hpos : ∀ N ∈ S.applicable, 0 < N) {U : MPOTensor da Da} {V : MPOTensor db Db}
    {W : MPOTensor dc Dc} (hUV : BalancedAncillaEquivalentUnderSymmetry S U V)
    (hVW : BalancedAncillaEquivalentUnderSymmetry S V W) :
    BalancedAncillaEquivalentUnderSymmetry S U W := by
  obtain ⟨hU, hV, k₁, pa, pb₁, hk₁, hpa, hpb₁, hphys₁, hstrict₁⟩ := hUV
  obtain ⟨-, hW, k₂, pb₂, pc, hk₂, hpb₂, hpc, hphys₂, hstrict₂⟩ := hVW
  have hk : 0 < k₁ * k₂ := Nat.mul_pos hk₁ hk₂
  have hphys : (pa * pb₂) * da = (pc * pb₁) * dc := by
    rw [mul_right_comm, hphys₁, mul_right_comm, mul_assoc, hphys₂]; ring
  let M : ℕ := dc * (pc * pb₁)
  have hM₁ : M = db * pb₁ * pb₂ := by
    dsimp [M]; rw [mul_left_comm, ← mul_assoc, ← hphys₂]; ring
  have h1 := strictlyEquivalentUnderSymmetry_lift_ancilla_block
    hk₁ hk₂ hpa hpb₁ hpb₂ rfl hphys₁ hM₁ hU hV hstrict₁
  have h2 := strictlyEquivalentUnderSymmetry_eq_congr (T' := (S.at M).block (k₁ * k₂)) rfl
    (U' := reindexPhysical (Equiv.arrowCongr (Equiv.refl (Fin (k₁ * k₂)))
      (finCongr (show M = db * (pb₁ * pb₂) by rw [hM₁, Nat.mul_assoc])))
      ((tensorPhysicalId V (pb₁ * pb₂)).blockOp (k₁ * k₂)))
    (V' := (tensorPhysicalId W (pc * pb₁)).blockOp (k₁ * k₂))
    (by rw [tensorPhysicalId_congr_right V (Nat.mul_comm pb₂ pb₁), reindexPhysical_blockOp]
        funext ⟨σ, τ⟩; simp [reindexPhysical])
    (by funext ⟨σ, τ⟩; simp [reindexPhysical]) rfl
    (strictlyEquivalentUnderSymmetry_lift_ancilla_block hk₂ hk₁ hpb₂ hpc hpb₁
      (Nat.mul_comm k₁ k₂) hphys₂ (by dsimp [M]; ring) hV hW hstrict₂)
  have hcomp := (strictlyEquivalentUnderSymmetry_trans
    (fun N hN ↦ (Nat.mul_pos_iff_of_pos_right hk).mp (hpos _ hN)) h1 h2).reindexPhysical
    (blockedAncillaEquiv (k₁ * k₂) hphys) (Equiv.refl _)
  refine ⟨hU, hW, k₁ * k₂, pa * pb₂, pc * pb₁, hk, Nat.mul_pos hpa hpb₂,
    Nat.mul_pos hpc hpb₁, hphys, strictlyEquivalentUnderSymmetry_eq_congr
      (symmetry_reindex_refl _) ?_ rfl (Equiv.ext fun _ ↦ funext fun _ ↦ rfl) hcomp⟩
  funext ⟨σ, τ⟩; simp [reindexPhysical, blockedAncillaEquiv]

/-! ### Common-ancilla stabilization and invariance -/

private theorem balancedAncilla_tensorPhysicalId_left_iff
    {S : FiniteChainOperatorSymmetryFamily} {U : MPOTensor da Da} {V : MPOTensor db Db}
    {m : ℕ} (hm : 0 < m) : BalancedAncillaEquivalentUnderSymmetry S (tensorPhysicalId U m) V ↔
      BalancedAncillaEquivalentUnderSymmetry S U V := by
  constructor
  · rintro ⟨hUm, hV, k, pa, pb, hk, hpa, hpb, hphys, hstrict⟩
    let eL := Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr (Nat.mul_assoc da m pa).symm)
    refine ⟨(isMPU_tensorPhysicalId_iff hm).mp hUm, hV, k, m * pa, pb, hk, Nat.mul_pos hm hpa,
      hpb, by rw [← hphys]; ring, strictlyEquivalentUnderSymmetry_eq_congr
        (symmetry_reindex_refl _) ?_ rfl (by ext σ i; simp [eL, blockedAncillaEquiv])
        (hstrict.reindexPhysical eL (Equiv.refl _))⟩
    rw [tensorPhysicalId_tensorPhysicalId, reindexPhysical_blockOp]; funext ⟨σ, τ⟩
    simp [reindexPhysical, eL]
  · rintro ⟨hU, hV, k, pa, pb, hk, hpa, hpb, hphys, hstrict⟩
    have hphys' : pa * (da * m) = (pb * m) * db := by rw [← mul_assoc, hphys]; ring
    let eR := Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr (Nat.mul_assoc db pb m).symm)
    refine ⟨hU.tensorPhysicalId m hm, hV, k, pa, pb * m, hk, hpa, Nat.mul_pos hpb hm, hphys',
      strictlyEquivalentUnderSymmetry_eq_congr
        (symmetry_at_block_reindex_finCongr S (Nat.mul_assoc db pb m).symm k) ?_
        (by funext ⟨σ, τ⟩; simp [reindexPhysical, eR])
        (by ext σ i; simp [blockedAncillaEquiv, eR])
        ((strictlyEquivalentUnderSymmetry_lift_ancilla_block hk Nat.one_pos hpa hpb hm
          (Nat.mul_one k).symm hphys rfl hU hV hstrict).reindexPhysical
          ((blockedAncillaEquiv k hphys').trans eR) eR)⟩
    rw [tensorPhysicalId_tensorPhysicalId, tensorPhysicalId_congr_right U (Nat.mul_comm m pa),
      reindexPhysical_blockOp, reindexPhysical_blockOp]; funext ⟨σ, τ⟩
    simp [reindexPhysical, blockedAncillaEquiv, eR]

/-- Attaching any positive identity ancilla yields `U ⊗ I_m ~ U`.
Source: arXiv:1703.09188, lines 1356--1366 and 2210--2215. -/
theorem balancedAncillaEquivalentUnderSymmetry_tensorPhysicalId_self
    (S : FiniteChainOperatorSymmetryFamily) {U : MPOTensor d D} (hU : IsMPU U)
    (hcf : MPTensor.IsMPUCanonicalForm U) (hinv : IsInvariantUnderSymmetry (S.at d) U)
    {m : ℕ} (hm : 0 < m) : BalancedAncillaEquivalentUnderSymmetry S (tensorPhysicalId U m) U :=
  (balancedAncilla_tensorPhysicalId_left_iff hm).mpr
    (BalancedAncillaEquivalentUnderSymmetry.refl S hU hcf hinv)

/-- Arbitrary positive identity ancillas preserve and reflect balanced-ancilla equivalence:
`U ⊗ I_{m₁} ~ V ⊗ I_{m₂} ↔ U ~ V` (including `m₁ = m₂ = d` in arXiv:1703.09188,
Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2215). -/
theorem balancedAncillaEquivalentUnderSymmetry_tensorPhysicalId_iff
    {S : FiniteChainOperatorSymmetryFamily} {U : MPOTensor da Da} {V : MPOTensor db Db}
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    BalancedAncillaEquivalentUnderSymmetry S (tensorPhysicalId U m₁) (tensorPhysicalId V m₂) ↔
      BalancedAncillaEquivalentUnderSymmetry S U V :=
  (balancedAncilla_tensorPhysicalId_left_iff hm₁).trans
    ⟨fun h ↦ ((balancedAncilla_tensorPhysicalId_left_iff hm₂).mp h.symm).symm,
     fun h ↦ ((balancedAncilla_tensorPhysicalId_left_iff hm₂).mpr h.symm).symm⟩

/-- Strict equivalence after adjoining a common positive identity ancilla `m > 0` (such as `m = d`
in arXiv:1703.09188, lines 2210--2215) implies balanced-ancilla equivalence. -/
theorem balancedAncillaEquivalentUnderSymmetry_of_commonAncilla_strictlyEquivalent
    {S : FiniteChainOperatorSymmetryFamily} {U : MPOTensor d Da} {V : MPOTensor d Db}
    (hU : IsMPU U) (hV : IsMPU V) {m : ℕ} (hm : 0 < m)
    (hstrict : StrictlyEquivalentUnderSymmetry (S.at (d * m)) (tensorPhysicalId U m)
      (tensorPhysicalId V m) (Equiv.refl _)) : BalancedAncillaEquivalentUnderSymmetry S U V :=
  ⟨hU, hV, 1, m, m, Nat.one_pos, hm, hm, rfl,
    strictlyEquivalentUnderSymmetry_eq_congr (symmetry_block_one_eq_reindex _).symm
      (blockOp_one_eq_reindexPhysical _).symm (blockOp_one_eq_reindexPhysical _).symm
      (Equiv.ext fun _ ↦ funext fun _ ↦ rfl)
      (hstrict.reindexPhysical (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _))⟩

/-! ### Canonical full-algebra symmetry families -/

/-- Adjoining an identity ancilla commutes with transposition, `(X ⊗ I)ᵀ = Xᵀ ⊗ I`.
Source: arXiv:1703.09188, lines 965--973 and 1356--1366. -/
lemma transpose_tensorPhysicalIdOperator {N : ℕ}
    (X : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (x : ℕ) :
    (tensorPhysicalIdOperator X x)ᵀ = tensorPhysicalIdOperator Xᵀ x := by
  ext σ τ; simp [tensorPhysicalIdOperator, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- **Transposition as a coherent symmetry family** (`X ↦ Xᵀ` at every dimension and positive
length). Source: arXiv:1703.09188, lines 965--973, 1258--1264, and 1356--1366. -/
def transposeSymmetryFamily : FiniteChainOperatorSymmetryFamily where
  applicable := {N | 0 < N}
  action := fun X ↦ Xᵀ
  tensorPhysicalId_semiconj _ x _ := fun X ↦ (transpose_tensorPhysicalIdOperator X x).symm

/-- **Adjunction (time reversal at all positive lengths) as a coherent symmetry family**
(`X ↦ Xᴴ`). Source: arXiv:1703.09188, lines 965--973 and 1356--1366. -/
def daggerSymmetryFamily : FiniteChainOperatorSymmetryFamily where
  applicable := {N | 0 < N}
  action := fun X ↦ Xᴴ
  tensorPhysicalId_semiconj _ x _ := fun X ↦ (conjTranspose_tensorPhysicalIdOperator X x).symm

private theorem balancedAncilla_iff_physicalMatrix_of_at_eq [NeZero d]
    (S : FiniteChainOperatorSymmetryFamily) (kind : PhysicalSymmetryKind)
    (hat : ∀ x : ℕ, S.at (d * x) =
      kind.withMatrix (physicalIdMatrix (1 : Matrix (Fin d) (Fin d) ℂ) x))
    (U : MPOTensor d Da) (V : MPOTensor d Db) :
    BalancedAncillaEquivalentUnderSymmetry S U V ↔
      EquivalentUnderPhysicalMatrixSymmetry kind 1 U V := by
  unfold BalancedAncillaEquivalentUnderSymmetry EquivalentUnderPhysicalMatrixSymmetry
  have hba (k x : ℕ) (h : x * d = x * d) : blockedAncillaEquiv k h = Equiv.refl _ :=
    Equiv.ext fun _ ↦ funext fun _ ↦ rfl
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨k, pa, pb, hk, hpa, -, hphys, hstrict⟩
    obtain rfl : pa = pb := mul_right_cancel₀ (NeZero.ne d) hphys
    rw [hba, hat] at hstrict; exact ⟨pa, hpa, k, hk, hstrict⟩
  · rintro ⟨x, hx, k, hk, hstrict⟩
    exact ⟨k, x, x, hk, hx, hx, rfl, by rwa [hba, hat]⟩

/-- On equal `d > 0`, `daggerSymmetryFamily` balanced-ancilla equivalence matches
`EquivalentUnderPhysicalMatrixSymmetry .dagger 1`. Source: arXiv:1703.09188, lines 965--973. -/
theorem balancedAncillaEquivalentUnderSymmetry_dagger_iff_physicalMatrix [NeZero d]
    (U : MPOTensor d Da) (V : MPOTensor d Db) :
    BalancedAncillaEquivalentUnderSymmetry daggerSymmetryFamily U V ↔
      EquivalentUnderPhysicalMatrixSymmetry .dagger 1 U V :=
  balancedAncilla_iff_physicalMatrix_of_at_eq _ .dagger (fun _ ↦ by
    simp [PhysicalSymmetryKind.withMatrix, physicalIdMatrix_one, daggerSymmetryFamily,
      FiniteChainOperatorSymmetryFamily.at, daggerSymmetry]) U V

/-- On equal `d > 0`, `transposeSymmetryFamily` balanced-ancilla equivalence matches
`EquivalentUnderPhysicalMatrixSymmetry .transpose 1`. Source: arXiv:1703.09188, lines 965--973. -/
theorem balancedAncillaEquivalentUnderSymmetry_transpose_iff_physicalMatrix [NeZero d]
    (U : MPOTensor d Da) (V : MPOTensor d Db) :
    BalancedAncillaEquivalentUnderSymmetry transposeSymmetryFamily U V ↔
      EquivalentUnderPhysicalMatrixSymmetry .transpose 1 U V :=
  balancedAncilla_iff_physicalMatrix_of_at_eq _ .transpose (fun _ ↦ by
    simp [PhysicalSymmetryKind.withMatrix, physicalIdMatrix_one, transposeSymmetryFamily,
      FiniteChainOperatorSymmetryFamily.at, transposeSymmetry]) U V

/-- On equal `d > 0`, `conjugationSymmetryFamily` balanced-ancilla equivalence matches
`EquivalentUnderPhysicalMatrixSymmetry .conjugation 1`. Source: arXiv:1703.09188, lines 965--973. -/
theorem balancedAncillaEquivalentUnderSymmetry_conjugation_iff_physicalMatrix [NeZero d]
    (U : MPOTensor d Da) (V : MPOTensor d Db) :
    BalancedAncillaEquivalentUnderSymmetry conjugationSymmetryFamily U V ↔
      EquivalentUnderPhysicalMatrixSymmetry .conjugation 1 U V :=
  balancedAncilla_iff_physicalMatrix_of_at_eq _ .conjugation (fun _ ↦ rfl) U V

/-! ### Index, time-reversal, and conjugation invariants under balanced ancillas -/

/-- **Balanced-ancilla equivalent tensors have equal MPU index.**
Source: arXiv:1703.09188, Theorem `IndexTh` (iv), lines 852--857, and lines 1356--1366. -/
theorem BalancedAncillaEquivalentUnderSymmetry.index_eq
    [NeZero da] [NeZero db] [NeZero Da] [NeZero Db] {S : FiniteChainOperatorSymmetryFamily}
    {U : MPOTensor da Da} {V : MPOTensor db Db} (hU : IsMPU U) (hV : IsMPU V)
    (h : BalancedAncillaEquivalentUnderSymmetry S U V) : hU.index = hV.index := by
  obtain ⟨-, -, k, pa, pb, hk, hpa, hpb, _, hstrict⟩ := h
  have : NeZero pa := ⟨hpa.ne'⟩; have : NeZero pb := ⟨hpb.ne'⟩
  rw [← hU.index_tensorPhysicalId pa, ← (hU.tensorPhysicalId pa hpa).index_blockOp k hk,
    StrictlyEquivalent.index_eq _ ((hV.tensorPhysicalId pb hpb).blockOp k hk)
      hstrict.toStrictlyEquivalent,
    (hV.tensorPhysicalId pb hpb).index_blockOp k hk, hV.index_tensorPhysicalId pb]

section TimeReversalInvariance

variable {ℓ₁ r₁ ℓ₂ r₂ : ℕ} {V₁ : MPOTensor da Da} {V₂ : MPOTensor db Db} {a₁ b₁ a₂ b₂}
  (hTR₁ : ∀ N : ℕ, 1 < N → Even N → mpo (V₁.blockOp 2) N = (mpo (V₁.blockOp 2) N)ᴴ)
  (hTR₂ : ∀ N : ℕ, 1 < N → Even N → mpo (V₂.blockOp 2) N = (mpo (V₂.blockOp 2) N)ᴴ)
  (T₁ : TwoSiteStandardFormData (ℓ := ℓ₁) (r := r₁) ((V₁.blockOp 2).blockOp 2) a₁ b₁)
  (T₂ : TwoSiteStandardFormData (ℓ := ℓ₂) (r := r₂) ((V₂.blockOp 2).blockOp 2) a₂ b₂)
include hTR₁ hTR₂ T₁ T₂

/-- **Second time-reversal sign invariance** under `timeReversalSymmetryFamily` with arbitrary
balanced ancillas. Source: arXiv:1703.09188, lines 1356--1366 and 1740--1743. -/
theorem BalancedAncillaEquivalentUnderSymmetry.timeReversalSign_eq
    (h : BalancedAncillaEquivalentUnderSymmetry timeReversalSymmetryFamily V₁ V₂) :
    timeReversalSign a₁ b₁ = timeReversalSign a₂ b₂ :=
  let ⟨hV₁, hV₂, _, _, _, hk, hpa, hpb, _, hstrict⟩ := h
  timeReversalSign_eq_of_blocked_ancilla_strictlyEquivalent hV₁ hV₂ hk hpa hpb hstrict
    hTR₁ hTR₂ T₁ T₂

/-- **Second time-reversal sign invariance** under `daggerSymmetryFamily` with arbitrary balanced
ancillas. Source: arXiv:1703.09188, lines 965--973 and 1740--1743. -/
theorem BalancedAncillaEquivalentUnderSymmetry.timeReversalSign_eq_of_dagger
    (h : BalancedAncillaEquivalentUnderSymmetry daggerSymmetryFamily V₁ V₂) :
    timeReversalSign a₁ b₁ = timeReversalSign a₂ b₂ :=
  timeReversalSign_eq hTR₁ hTR₂ T₁ T₂
    (BalancedAncillaEquivalentUnderSymmetry.mono_applicable (S₁ := daggerSymmetryFamily)
      (S₂ := timeReversalSymmetryFamily) (fun _ hN ↦ hN.1) (fun _ ↦ rfl) h)

end TimeReversalInvariance

private noncomputable def isMPUCanonicalFormII_tensorPhysicalId
    {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (p : ℕ) (hp : 0 < p) :
    IsMPUCanonicalFormII (tensorPhysicalId U p) where
  isMPU := hU.isMPU.tensorPhysicalId p hp
  cfii := tensorPhysicalIdCFIIData U hU.cfii p hp
  fullSupport_eq := hasFullSupport_tensorPhysicalIdCFIIData U hU.cfii hU.hasFullSupport p hp
  ρ := hU.ρ; ρ_posDef := hU.ρ_posDef; ρ_isDiag := hU.ρ_isDiag; ρ_trace := hU.ρ_trace
  ρ_fixed := by rw [transferMap_normalizedFlattening_tensorPhysicalId U p hp]; exact hU.ρ_fixed

private theorem isMPUSimple_tensorPhysicalId {U : MPOTensor d D} (hU : IsMPUSimple U) (p : ℕ) :
    IsMPUSimple (tensorPhysicalId U p) := by
  have hdl : doubleLayerTensor (tensorPhysicalId U p) =
      tensorPhysicalId (doubleLayerTensor U) p := by
    funext ⟨ia, kb⟩; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective ia
    obtain ⟨⟨k, b⟩, rfl⟩ := finProdFinEquiv.surjective kb
    have hz (j : Fin d) (c : Fin p) (hc : c ≠ a ∨ c ≠ b) :
        physicalAdjointTensor (tensorPhysicalId U p) (finProdFinEquiv (i, a),
          finProdFinEquiv (j, c)) ⊗ₖ tensorPhysicalId U p (finProdFinEquiv (j, c),
          finProdFinEquiv (k, b)) = 0 := by
      rcases hc with h | h <;>
        (ext x y; simp [physicalAdjointTensor, tensorPhysicalId, Matrix.kroneckerMap_apply, h])
    have hs : (∑ jc : Fin (d * p), physicalAdjointTensor (tensorPhysicalId U p)
          (finProdFinEquiv (i, a), jc) ⊗ₖ tensorPhysicalId U p (jc, finProdFinEquiv (k, b))) =
        if a = b then ∑ j : Fin d, physicalAdjointTensor U (i, j) ⊗ₖ U (j, k) else 0 := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; by_cases hab : a = b
      · subst hab; simp only [ite_true]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a (fun c _ hca ↦ hz j c (Or.inl hca)) (by simp)]
        ext x y; simp [physicalAdjointTensor, tensorPhysicalId, Matrix.kroneckerMap_apply]
      · simp only [hab, ite_false]; exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero
          fun c _ ↦ hz j c (if h : c = a then Or.inr (h ▸ hab) else Or.inl h)
    simp only [doubleLayerTensor_apply]; rw [hs]
    by_cases h : a = b <;> simp [tensorPhysicalId, h]
  obtain ⟨a, b, h₁, h₂⟩ := hU; refine ⟨a, b, fun ia jb ↦ ?_, fun ia jb kc ld ↦ ?_⟩
  · rw [hdl]; by_cases hmod : ia.modNat = jb.modNat
    · have hdiv : ia.divNat = jb.divNat ↔ ia = jb := ⟨fun hd ↦
        finProdFinEquiv.symm.injective (Prod.ext hd hmod), fun h ↦ by subst h; rfl⟩
      simp only [tensorPhysicalId, hmod, ite_true, h₁, hdiv]
    · simp [tensorPhysicalId, hmod, show ia ≠ jb from fun h ↦ hmod (congrArg Fin.modNat h)]
  · rw [hdl]; by_cases h1 : ia.modNat = jb.modNat <;> by_cases h2 : kc.modNat = ld.modNat <;>
      simp only [tensorPhysicalId, h1, h2, ite_true, ite_false, mul_zero, zero_mul, h₂]

private theorem isConjugationCaseI_iff_of_tensorPhysicalId_blockOp {𝒰 : MPOTensor d D}
    (h : IsMPUCanonicalFormII 𝒰)
    (hc : IsInvariantUnderSymmetry (conjugationSymmetry (Fin d)) 𝒰)
    {ℓ r p m k k' ℓ' r' : ℕ} (hm : m = d * p) {u v u' v'}
    (S : TwoSiteStandardFormData (ℓ := ℓ) (r := r) (𝒰.blockOp 2) u v)
    (S' : TwoSiteStandardFormData (ℓ := ℓ') (r := r') ((((reindexPhysical (finCongr hm)
      (tensorPhysicalId 𝒰 p)).blockOp k).blockOp k').blockOp 2) u' v')
    (hcase' : IsConjugationCaseI u' v' ∨ IsConjugationCaseII u' v') :
    (IsConjugationCaseI u v ↔ IsConjugationCaseI u' v') ∧
      (IsConjugationCaseII u v ↔ IsConjugationCaseII u' v') := by
  have : NeZero D := h.neZero_bond
  obtain ⟨X, hX⟩ := h.exists_conjugation_gauge fun N hN ↦ (hc (by omega : 0 < N)).symm
  have hg := blockOp_two_map_star_of_conjugation_gauge X.2 hX
  have hs := h.mul_map_star_eq_one_or_neg_one_of_conjugation_gauge X hg
  have hg_id (i j : Fin m) : ((reindexPhysical (finCongr hm) (tensorPhysicalId 𝒰 p))
      (i, j)).map (starRingEnd ℂ) = (X : Matrix (Fin D) (Fin D) ℂ)ᴴ *
        (reindexPhysical (finCongr hm) (tensorPhysicalId 𝒰 p)) (i, j) * X := by
    dsimp [reindexPhysical]
    by_cases hmod : (Fin.cast hm i).modNat = (Fin.cast hm j).modNat <;>
      simp [tensorPhysicalId, hmod, hX]
  have hg' := blockOp_two_map_star_of_conjugation_gauge X.2 (blockOp_map_star_of_conjugation_gauge
    X.2 (blockOp_map_star_of_conjugation_gauge X.2 hg_id k) k')
  obtain ⟨hI, hII⟩ := S.isConjugationCase_iff_sign
    (S.isConjugationCase_of_conjugation fun N hN ↦ (hc.blockOp_conjugation (by norm_num) hN).symm)
    X 1 hg hs
  obtain ⟨hI', hII'⟩ := S'.isConjugationCase_iff_sign hcase' X 1 hg' hs
  exact ⟨hI.trans hI'.symm, hII.trans hII'.symm⟩

section ConjugationInvariance

variable {ℓ₁ r₁ ℓ₂ r₂ : ℕ} {𝒰₁ : MPOTensor da Da} {𝒰₂ : MPOTensor db Db}
  (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
  (hs₁ : IsMPUSimple 𝒰₁) (hs₂ : IsMPUSimple 𝒰₂)
  (hc₁ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin da)) 𝒰₁)
  (hc₂ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin db)) 𝒰₂) {u₁ v₁ u₂ v₂}
  (S₁ : TwoSiteStandardFormData (ℓ := ℓ₁) (r := r₁) (𝒰₁.blockOp 2) u₁ v₁)
  (S₂ : TwoSiteStandardFormData (ℓ := ℓ₂) (r := r₂) (𝒰₂.blockOp 2) u₂ v₂)
include h₁ h₂ hs₁ hs₂ hc₁ hc₂ S₁ S₂

/-- **Balanced-ancilla equivalent conjugation-invariant MPUs lie in the same case of `corconj`**,
across arbitrary `da, db` and positive balanced ancillas. Source: arXiv:1703.09188,
Corollary `cor:equiv-under-conjugation` (lines 1548--1554) and lines 1791--1805. -/
theorem same_case_of_balancedAncillaEquivalentUnderSymmetry_conjugation
    (hE : BalancedAncillaEquivalentUnderSymmetry conjugationSymmetryFamily 𝒰₁ 𝒰₂) :
    (IsConjugationCaseI u₁ v₁ ∧ IsConjugationCaseI u₂ v₂) ∨
      (IsConjugationCaseII u₁ v₁ ∧ IsConjugationCaseII u₂ v₂) := by
  obtain ⟨-, -, k, pa, pb, hk, hpa, hpb, hphys, H⟩ := hE
  have hm : db * pb = da * pa := by rw [Nat.mul_comm db pb, Nat.mul_comm da pa, hphys]
  let 𝒰₁' := reindexPhysical (finCongr hm) (tensorPhysicalId 𝒰₁ pa)
  have hH' : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin k → Fin (db * pb)))
      (𝒰₁'.blockOp k) ((tensorPhysicalId 𝒰₂ pb).blockOp k) (Equiv.refl _) := by
    rw [conjugationSymmetryFamily_at, conjugationSymmetry_block hk] at H
    refine strictlyEquivalentUnderSymmetry_eq_congr (conjugationSymmetry_reindex _) ?_ rfl
      (Equiv.ext fun _ ↦ funext fun _ ↦ rfl)
      (H.reindexPhysical (blockedAncillaEquiv k hphys).symm (Equiv.refl _))
    dsimp only [𝒰₁']; rw [reindexPhysical_blockOp]; funext ⟨σ, τ⟩
    simp [reindexPhysical, blockedAncillaEquiv]
  obtain ⟨k', hk', ℓ', r', u, v, hu, hv, hu', hv', ⟨T₁⟩, ⟨T₂⟩, hinv⟩ :=
    exists_gate_path_of_strictlyEquivalentUnderSymmetry (fun _ hN ↦ hN)
      (((isMPUCanonicalFormII_tensorPhysicalId h₁ pa hpa).reindexPhysical
        (finCongr hm)).blockOp k hk)
      ((isMPUCanonicalFormII_tensorPhysicalId h₂ pb hpb).blockOp k hk)
      (((isMPUSimple_tensorPhysicalId hs₁ pa).reindexPhysical (finCongr hm)).blockOp k hk)
      ((isMPUSimple_tensorPhysicalId hs₂ pb).blockOp k hk) hH'
  have : NeZero ℓ' := ⟨T₁.left_pos.ne'⟩; have : NeZero r' := ⟨T₁.right_pos.ne'⟩
  have : Nonempty (Fin k' → Fin k → Fin (db * pb)) :=
    ⟨fun _ _ ↦ ⟨0, Nat.mul_pos (Fin.pos_iff_nonempty.mpr h₂.nonempty_phys) hpb⟩⟩
  have hcase (p : unitInterval) :
      IsConjugationCaseI (u p) (v p) ∨ IsConjugationCaseII (u p) (v p) := by
    have hp := hinv p; rw [conjugationSymmetry_block (by omega)] at hp
    have hG := isInvariantUnderSymmetry_conjugation_reindexPhysical
      (twoSiteDirectBlockEquiv (Fin k → Fin (db * pb)) k').symm hp
    rw [reindexPhysical_symm_reindexPhysical] at hG
    exact (standardFormTensorOfGatesData (u p) (v p) (hu' p)
      (hv' p)).isConjugationCase_of_conjugation fun N hN ↦ (hG hN).symm
  obtain ⟨hI₁, hII₁⟩ := isConjugationCaseI_iff_of_tensorPhysicalId_blockOp
    h₁ hc₁ hm S₁ T₁ (hcase 0)
  obtain ⟨hI₂, hII₂⟩ := isConjugationCaseI_iff_of_tensorPhysicalId_blockOp
    h₂ hc₂ rfl S₂ T₂ (hcase 1)
  rcases isConjugationCase_const_of_path hu (fun p ↦ (hu' p).2) hcase with h | h
  · exact Or.inl ⟨hI₁.mpr (h 0), hI₂.mpr (h 1)⟩
  · exact Or.inr ⟨hII₁.mpr (h 0), hII₂.mpr (h 1)⟩

/-- **MPS conjugation sign invariance** under unrestricted balanced-ancilla equivalence.
Source: arXiv:1703.09188, Proposition `prop:mps-class-eq-mpu-class-for-conjugation`,
lines 1761--1805. -/
theorem mps_conjugation_sign_iff_of_balancedAncillaEquivalentUnderSymmetry
    (G₁ : Matrix.unitaryGroup (Fin Da) ℂ) (ζ₁ : ℂ)
    (hg₁ : ∀ i j, (𝒰₁ (i, j)).map (starRingEnd ℂ) =
      ζ₁ • ((G₁ : Matrix (Fin Da) (Fin Da) ℂ)ᴴ * 𝒰₁ (i, j) * G₁))
    (G₂ : Matrix.unitaryGroup (Fin Db) ℂ) (ζ₂ : ℂ)
    (hg₂ : ∀ i j, (𝒰₂ (i, j)).map (starRingEnd ℂ) =
      ζ₂ • ((G₂ : Matrix (Fin Db) (Fin Db) ℂ)ᴴ * 𝒰₂ (i, j) * G₂))
    (hE : BalancedAncillaEquivalentUnderSymmetry conjugationSymmetryFamily 𝒰₁ 𝒰₂) :
    ((G₁ : Matrix (Fin Da) (Fin Da) ℂ) * (G₁ : Matrix (Fin Da) (Fin Da) ℂ).map
        (starRingEnd ℂ) = 1 ↔
      (G₂ : Matrix (Fin Db) (Fin Db) ℂ) * (G₂ : Matrix (Fin Db) (Fin Db) ℂ).map
        (starRingEnd ℂ) = 1) := by
  have hsign {d D ℓ r : ℕ} {𝒰 : MPOTensor d D} (h : IsMPUCanonicalFormII 𝒰)
      (hc : IsInvariantUnderSymmetry (conjugationSymmetry (Fin d)) 𝒰) {u v}
      (S : TwoSiteStandardFormData (ℓ := ℓ) (r := r) (𝒰.blockOp 2) u v)
      (G : Matrix.unitaryGroup (Fin D) ℂ) (ζ : ℂ)
      (hg : ∀ i j, (𝒰 (i, j)).map (starRingEnd ℂ) =
        ζ • ((G : Matrix (Fin D) (Fin D) ℂ)ᴴ * 𝒰 (i, j) * G)) : IsConjugationCaseI u v ↔
        (G : Matrix (Fin D) (Fin D) ℂ) *
          (G : Matrix (Fin D) (Fin D) ℂ).map (starRingEnd ℂ) = 1 := by
    have : NeZero D := h.neZero_bond
    have h2 := blockOp_two_map_star_eq_of_gauge (G : Matrix (Fin D) (Fin D) ℂ)
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp G.2) ζ hg
    exact (S.isConjugationCase_iff_sign (S.isConjugationCase_of_conjugation fun N hN ↦
      (hc.blockOp_conjugation (by norm_num) hN).symm) G _ h2
      (h.mul_map_star_eq_one_or_neg_one_of_conjugation_gauge G h2)).1
  have : NeZero ℓ₁ := ⟨S₁.left_pos.ne'⟩; have : NeZero r₁ := ⟨S₁.right_pos.ne'⟩
  have : NeZero ℓ₂ := ⟨S₂.left_pos.ne'⟩; have : NeZero r₂ := ⟨S₂.right_pos.ne'⟩
  rw [← hsign h₁ hc₁ S₁ G₁ ζ₁ hg₁, ← hsign h₂ hc₂ S₂ G₂ ζ₂ hg₂]
  have ex₁ := not_isConjugationCaseI_and_isConjugationCaseII (v := v₁) S₁.u_unitary.2
  have ex₂ := not_isConjugationCaseI_and_isConjugationCaseII (v := v₂) S₂.u_unitary.2
  rcases same_case_of_balancedAncillaEquivalentUnderSymmetry_conjugation
      h₁ h₂ hs₁ hs₂ hc₁ hc₂ S₁ S₂ hE with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ ↦ b, fun _ ↦ a⟩
  · exact ⟨fun h ↦ absurd ⟨h, a⟩ ex₁, fun h ↦ absurd ⟨h, b⟩ ex₂⟩

end ConjugationInvariance

/-- **On equal-dimension simple CFII MPUs of equal ranks, conjugation balanced-ancilla equivalence
coincides with minimal coprime-pair equivalence.**
Source: arXiv:1703.09188, lines 1450--1460 and 1548--1567. -/
theorem balancedAncillaEquivalentUnderSymmetry_conjugation_iff_equivalentUnderSymmetry
    {ℓ r : ℕ} {𝒰₁ : MPOTensor d Da} {𝒰₂ : MPOTensor d Db}
    (h₁ : IsMPUCanonicalFormII 𝒰₁) (h₂ : IsMPUCanonicalFormII 𝒰₂)
    (hs₁ : IsMPUSimple 𝒰₁) (hs₂ : IsMPUSimple 𝒰₂)
    (hc₁ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin d)) 𝒰₁)
    (hc₂ : IsInvariantUnderSymmetry (conjugationSymmetry (Fin d)) 𝒰₂) {u₁ u₂ v₁ v₂}
    (S₁ : TwoSiteStandardFormData (ℓ := ℓ) (r := r) (𝒰₁.blockOp 2) u₁ v₁)
    (S₂ : TwoSiteStandardFormData (ℓ := ℓ) (r := r) (𝒰₂.blockOp 2) u₂ v₂) :
    BalancedAncillaEquivalentUnderSymmetry conjugationSymmetryFamily 𝒰₁ 𝒰₂ ↔
      EquivalentUnderSymmetry conjugationSymmetryFamily 𝒰₁ 𝒰₂ := by
  refine ⟨fun hE ↦ ?_, EquivalentUnderSymmetry.toBalancedAncilla⟩
  by_cases hpar : Even ℓ ∧ Even r
  · exact equivalentUnderSymmetry_conjugation_of_same_case h₁ h₂ S₁ S₂ hpar.1 hpar.2
      (same_case_of_balancedAncillaEquivalentUnderSymmetry_conjugation
        h₁ h₂ hs₁ hs₂ hc₁ hc₂ S₁ S₂ hE)
  · exact equivalentUnderSymmetry_conjugation_of_odd h₁ h₂ hc₁ hc₂ S₁ S₂
      (by rwa [not_and_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hpar)

end MPOTensor
