/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalityChain
import TNLean.MPS.Examples.ControlledZ.ControlledZEdgeHamiltonianConjugation
import TNLean.MPS.Examples.ControlledZ.ControlledZExtendedFamily
import TNLean.MPS.Examples.ControlledZ.ControlledZPhaseSeparation
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsLSymbolBridge
import TNLean.MPS.Examples.ControlledZ.ControlledZToffoliDisentangling
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalExactPhase

/-!
# Controlled-Z SIMPS converse path and two-way phase classification

Completes the pointwise-normal exact-MPS phase classification of normal `ℤ₂ × ℤ₂`
split-index matrix product states (SIMPS) under the combined non-on-site symmetry
`combinedFamily` (`∏ Z` and `∏ CZ`):
* `isNormal_rotatePhysical_isometry`, `IsMPOIntertwiningEmbedding.exists_actionData_lSymbol_eq`:
  normality preservation and exact `L`-symbol transport along isometric MPO-intertwining embeddings.
* `IsSameCombinedSymmetryPointwiseMPSPhase` and
  `isSameCombinedSymmetryPointwiseMPSPhase_of_direct_blockFin_path`: pointwise-normal exact-MPS
  phase equivalence under `combinedFamily`.
* `IsSameCombinedSymmetryPointwiseMPSPhase.H2π_eq` (necessity),
  `IsSameCombinedSymmetryPointwiseMPSPhase.of_simps_H2π_eq` (converse via depth-1 Toffoli
  disentangling, `commonPhysicalInjectiveGappedPath`, and 3-site `edgeMPU`-conjugated
  Hamiltonian/MPS path), `simps_isSameCombinedSymmetryPointwiseMPSPhase_iff` (two-way
  classification), and `simps_binary_phase_classification` (binary classification against
  `zeroState` and `stateTensor`).

**Scope restriction (interior exact-MPS ground-path hypothesis):**
`IsSameCombinedSymmetryPointwiseMPSPhase` and the two-way and binary classification theorems
(`IsSameCombinedSymmetryPointwiseMPSPhase.H2π_eq`,
`IsSameCombinedSymmetryPointwiseMPSPhase.of_simps_H2π_eq`,
`simps_isSameCombinedSymmetryPointwiseMPSPhase_iff`, and `simps_binary_phase_classification`)
classify phases within continuous uniformly gapped MPO-symmetric nearest-neighbour Hamiltonian
paths whose interior unique ground lines ($N \ge 2$) are represented pointwise by normal
finite-bond MPS of uniformly bounded bond dimension (`MPOPointwiseNormalMPSGroundPath`), rather
than unrestricted gapped paths whose interior ground states need not be exact finite-bond MPS.
Documented in `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## References
* Stephen, arXiv:2404.15883, §§3.4, 6.3; Franco Rubio–Bochniak–Cirac, arXiv:2502.20257,
  line 3970.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, §§4–5.
* Schuch–Pérez-García–Cirac, arXiv:1010.3732, §II.F.2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.LSymbolBlocking
open TNLean.MPS.MPOPointwiseGroundPathClass
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker ScalarCohomology

namespace ControlledZGauging

-- This simplification lemma would search for an `IsEmpty` instance at every sum over an index
-- type of the tensors below.
attribute [-simp] Finset.univ_eq_empty

/-! ### Isometric MPO-intertwining embeddings and `L`-symbol transport -/

private lemma isMPOIntertwiningEmbedding_refl {G : Type} [Group G] {d : ℕ}
    (F : GroupFamily G (Fin d)) (fd : F.FusionData) : IsMPOIntertwiningEmbedding F fd F fd 1 :=
  ⟨by simp, rfl, fun _ _ _ ↦ by simp [Matrix.one_apply], fun _ _ ↦ by
    ext x y; simp [Matrix.submatrix_apply]⟩

private lemma isMPOIntertwiningEmbedding_comp {G : Type} [Group G] {d₀ d₁ d₂ : ℕ}
    {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData} {F₁ : GroupFamily G (Fin d₁)}
    {fd₁ : F₁.FusionData} {F₂ : GroupFamily G (Fin d₂)} {fd₂ : F₂.FusionData}
    {E₁ : Matrix (Fin d₁) (Fin d₀) ℂ} {E₂ : Matrix (Fin d₂) (Fin d₁) ℂ}
    (h₂ : IsMPOIntertwiningEmbedding F₁ fd₁ F₂ fd₂ E₂)
    (h₁ : IsMPOIntertwiningEmbedding F₀ fd₀ F₁ fd₁ E₁) :
    IsMPOIntertwiningEmbedding F₀ fd₀ F₂ fd₂ (E₂ * E₁) := by
  rcases F₁ with ⟨bd₁, hbd₁, T₁⟩; rcases F₂ with ⟨bd₂, hbd₂, T₂⟩
  rcases h₁ with ⟨hE₁, hbd10, hT₁, hV₁⟩
  rcases h₂ with ⟨hE₂, hbd21, hT₂, hV₂⟩
  dsimp only at hbd10 hbd21; subst hbd10; subst hbd21
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E₂ᴴ, hE₂,
    Matrix.one_mul, hE₁], rfl, fun g i j ↦ ?_, fun g h ↦ by
    ext α β; simpa using (congrFun (congrFun (hV₂ g h) α) β).trans
      (by simpa using congrFun (congrFun (hV₁ g h) α) β)⟩
  have h1 (a) :
      ∑ m, E₁ m j • T₁ g (a, m) = ∑ j', E₁ a j' • F₀.tensor g (j', j) := by
    simpa using hT₁ g a j
  have h2 (m) : ∑ k, E₂ k m • T₂ g (i, k) = ∑ a, E₂ i a • T₁ g (a, m) := by
    simpa using hT₂ g i m
  simpa only [Matrix.submatrix_id_id, finCongr_refl, Equiv.refl_toEmbedding, Equiv.coe_refl] using
    (show ∑ k, (E₂ * E₁) k j • T₂ g (i, k) =
        ∑ j', (E₂ * E₁) i j' • F₀.tensor g (j', j) by
      simp only [Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]; simp_rw [mul_comm (E₂ _ _), mul_smul, ← Finset.smul_sum, h2,
        Finset.smul_sum, ← mul_smul]; rw [Finset.sum_comm]
      simp_rw [mul_comm (E₁ _ _), mul_smul, ← Finset.smul_sum, h1,
        Finset.smul_sum, ← mul_smul]
      rw [Finset.sum_comm])

private lemma list_prod_sum_fin {α : Type*} [Fintype α] {R : Type*} [Semiring R] :
    ∀ {L : ℕ} (F : Fin L → α → R),
      (List.ofFn fun r ↦ ∑ a : α, F r a).prod =
        ∑ u : Fin L → α, (List.ofFn fun r ↦ F r (u r)).prod
  | 0, _ => by simp [List.ofFn_zero]
  | L + 1, F => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_sum_fin (fun r ↦ F r.succ), Finset.sum_mul,
      ← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 1) ↦ α))
        (fun p ↦ (List.ofFn fun r ↦ F r (Fin.cons (α := fun _ ↦ α) p.1 p.2 r)).prod)
        _ (fun p ↦ by simp [Fin.consEquiv_apply]), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
        rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]; rfl

private lemma isMPOIntertwiningEmbedding_blockFin {G : Type} [Group G] {d₀ d L : ℕ}
    {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData} {F : GroupFamily G (Fin d)}
    {fd : F.FusionData} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hemb : IsMPOIntertwiningEmbedding F₀ fd₀ F fd E) :
    IsMPOIntertwiningEmbedding (groupFamilyBlockFin F₀ L) (fusionDataBlockFin fd₀ L)
      (groupFamilyBlockFin F L) (fusionDataBlockFin fd L) (blockKronFin L E) := by
  rcases F with ⟨bd, hbd_pos, T⟩; rcases hemb with ⟨hE, hbd, hT, hV⟩
  dsimp only at hbd; subst hbd
  refine ⟨by rw [blockKronFin, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv (Matrix.piKronecker fun _ : Fin L ↦ E)ᴴ _ _ _ _,
    Matrix.piKronecker_const_isometry E hE L,
    Matrix.submatrix_one_equiv], rfl, fun g i j ↦ ?_, hV⟩
  set s := (blockFinEquiv d L).symm i; set t := (blockFinEquiv d₀ L).symm j
  have hL : (∑ k, blockKronFin L E k j •
      (groupFamilyBlockFin ⟨F₀.bondDim, hbd_pos, T⟩ L).tensor g (i, k)) =
      (List.ofFn fun r : Fin L ↦ ∑ a, E a (t r) • T g (s r, a)).prod := by
    rw [← (blockFinEquiv d L).sum_comp, list_prod_sum_fin]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [blockKronFin, Matrix.piKronecker_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply,
        groupFamilyBlockFin, Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply,
        MPOTensor.blockOp_apply_eq_evalWord, ← kraus_evalWord_ofFn_pair, evalWord_ofFn_eq_prod,
        List.prod_ofFn_smul]; rfl
  have hR : (∑ j', blockKronFin L E i j' • (groupFamilyBlockFin F₀ L).tensor g (j', j)) =
      (List.ofFn fun r : Fin L ↦ ∑ a, E (s r) a • F₀.tensor g (a, t r)).prod := by
    rw [← (blockFinEquiv d₀ L).sum_comp, list_prod_sum_fin]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [blockKronFin, Matrix.piKronecker_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply,
        groupFamilyBlockFin, Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply,
        MPOTensor.blockOp_apply_eq_evalWord, ← kraus_evalWord_ofFn_pair, evalWord_ofFn_eq_prod,
        List.prod_ofFn_smul]; rfl
  have hp := congrArg List.prod (congrArg List.ofFn
    (funext fun r ↦ by simpa using hT g (s r) (t r)))
  ext α β; simp only [Matrix.submatrix_apply, finCongr_apply]
  exact congrFun (congrFun (hL.trans (hp.trans hR.symm)) α) β

private lemma evalWord_rotatePhysical {d₀ d D : ℕ} (E : Matrix (Fin d) (Fin d₀) ℂ)
    (A : MPSTensor d₀ D) (w : List (Fin d)) :
    Kraus.evalWord (rotatePhysical E A) w =
      ∑ s : Fin w.length → Fin d₀,
        (∏ k : Fin w.length, E (w.get k) (s k)) • Kraus.evalWord A (List.ofFn s) := by
  have h := list_prod_sum_fin (fun (k : Fin w.length) (a : Fin d₀) ↦ E (w.get k) a • A a)
  rw [← show Kraus.evalWord (rotatePhysical E A) w =
      (List.ofFn fun k : Fin w.length ↦ ∑ a, E (w.get k) a • A a).prod by
    conv_lhs => rw [← List.ofFn_get w]
    exact evalWord_ofFn_eq_prod (rotatePhysical E A) w.get] at h
  exact h.trans (Finset.sum_congr rfl fun s _ ↦ by
    rw [List.prod_ofFn_smul, evalWord_ofFn_eq_prod])

/-- An isometric `rotatePhysical` preserves `Kraus.IsNormal`. -/
theorem isNormal_rotatePhysical_isometry {d₀ d D : ℕ} {A : MPSTensor d₀ D}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (hE : Eᴴ * E = 1) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (rotatePhysical E A) := by
  obtain ⟨L, hL, hInj⟩ := hA; refine ⟨L, hL, ?_⟩
  rw [Kraus.isNBlkInjective_iff_isInjective_block] at hInj ⊢
  rw [MPSTensor.block_rotatePhysical]
  exact isInjective_kraus_isometry _ (Matrix.piKronecker fun _ : Fin L ↦ E)
    (Matrix.piKronecker_const_isometry E hE L) hInj

/-- Transport of `FixesMPV`, `ActionData`, and exact `L`-symbols along an
`IsMPOIntertwiningEmbedding` for any normal MPS tensor (`arXiv:2203.12563v3`, §5;
`arXiv:2404.15883`, §6.3). -/
theorem IsMPOIntertwiningEmbedding.exists_actionData_lSymbol_eq {G : Type} [Group G]
    {d₀ d D₀ : ℕ} {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData}
    {F : GroupFamily G (Fin d)} {fd : F.FusionData} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hemb : IsMPOIntertwiningEmbedding F₀ fd₀ F fd E)
    {A₀ : MPSTensor d₀ D₀} (hA₀ : Kraus.IsNormal A₀) (hD₀ : 0 < D₀)
    (hinv₀ : ∀ g, FixesMPV (F₀.tensor g) A₀) (ad₀ : F₀.ActionData A₀) :
    (∀ g, FixesMPV (F.tensor g) (rotatePhysical E A₀)) ∧
      ∃ ad' : F.ActionData (rotatePhysical E A₀), ∀ g h : G,
        PermutationCochains.twoCochainEquiv.symm (ad'.lSymbol fd) () g h =
          PermutationCochains.twoCochainEquiv.symm (ad₀.lSymbol fd₀) () g h := by
  rcases F with ⟨bd, hbd_pos, T⟩; rcases hemb with ⟨hE, hbd, hT, hV⟩
  dsimp only at hbd; subst hbd
  have hT' (g i j) : ∑ k, E k j • T g (i, k) = ∑ j', E i j' • F₀.tensor g (j', j) := by
    simpa using hT g i j
  have hV' (g h) : fd.V g h = fd₀.V g h := by
    ext x y; simpa using congrFun (congrFun (hV g h) x) y
  have hact_eq {χ : ℕ} (M₀ : MPOTensor d₀ χ) (M : MPOTensor d χ)
      (hM : ∀ i j, ∑ k, E k j • M (i, k) = ∑ j', E i j' • M₀ (j', j)) :
      actTensor M (rotatePhysical E A₀) =
        rotatePhysical E (actTensor M₀ A₀) := funext fun i ↦ by
    ext x y; obtain ⟨⟨l, α⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨r, β⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [actTensor_apply, rotatePhysical_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
    have hpt (j) : (∑ k, M (i, k) l r * E k j) = ∑ j', E i j' * M₀ (j', j) l r := by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (E _ _)] using
        congrFun (congrFun (hM i j) l) r
    simp_rw [hpt, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  have hinv' : ∀ g, FixesMPV (T g) (rotatePhysical E A₀) := fun g N hN ↦ by
    rw [mpo_mulVec_mpv, hact_eq (F₀.tensor g) (T g) (hT' g)]; funext σ
    rw [mpv_eq, coeff_eq, mpv_eq, coeff_eq, evalWord_rotatePhysical, evalWord_rotatePhysical,
      Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Matrix.trace_smul, Matrix.trace_smul]; congr 1
    have hpt := congrFun (hinv₀ g N hN) (s ∘ finCongr (List.length_ofFn).symm)
    rw [congrFun (mpo_mulVec_mpv (F₀.tensor g) A₀ N) _] at hpt
    simpa only [mpv_eq, coeff_eq, show List.ofFn (s ∘ finCongr (List.length_ofFn).symm) =
      List.ofFn s from List.ext_getElem (by simp) fun _ _ _ ↦ by simp] using hpt
  let F' : GroupFamily G (Fin d) := ⟨F₀.bondDim, hbd_pos, T⟩
  let ad' : F'.ActionData (rotatePhysical E A₀) :=
    { V := ad₀.V, W := ad₀.W
      isReduction := fun g ↦ IsReduction.iff_forall_evalWord.mpr fun w ↦ by
        rw [hact_eq (F₀.tensor g) (T g) (hT' g), evalWord_rotatePhysical, evalWord_rotatePhysical,
          Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul, (ad₀.isReduction g).evalWord] }
  refine ⟨hinv', ad', fun g h ↦ Units.ext ?_⟩
  have hmul (i j) : ∑ k, E k j • mulTensor (T g) (T h) (i, k) =
      ∑ j', E i j' • mulTensor (F₀.tensor g) (F₀.tensor h) (j', j) := by
    ext x y; obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective y
    simp only [mulTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [mul_left_comm (E _ _), ← Finset.mul_sum]
    have hh (m) : (∑ k, E k j * T h (m, k) l₂ r₂) =
        ∑ j'', E m j'' * F₀.tensor h (j'', j) l₂ r₂ := by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun (hT' h m j) l₂) r₂
    simp_rw [hh, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
    have hg (j'') : (∑ m, T g (i, m) l₁ r₁ * E m j'') =
        ∑ j', E i j' * F₀.tensor g (j', j'') l₁ r₁ := by
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (E _ _)] using
        congrFun (congrFun (hT' g i j'') l₁) r₁
    simp_rw [hg, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  symm; refine ActionData.eq_lSymbol_of_isDressedProportional fd ad'
    (isNormal_rotatePhysical_isometry hE hA₀) hD₀ hinv' g h ?_
  obtain ⟨N₀, hN₀⟩ := ad₀.isDressedProportional_lSymbol (fd := fd₀) hA₀ hinv₀ () g h
  refine ⟨N₀, fun w hw ↦ ?_⟩
  have hfuse : ad'.fuseV fd g h = ad₀.fuseV fd₀ g h := by
    change ad₀.V (g * h) * kronId (fd.V g h) D₀ = ad₀.V (g * h) * kronId (fd₀.V g h) D₀
    rw [hV']
  rw [hact_eq _ _ hmul, evalWord_rotatePhysical, hfuse, Matrix.mul_sum, Matrix.mul_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Matrix.mul_smul, Matrix.mul_smul, show ad'.actV g h = ad₀.actV g h from rfl,
      hN₀ (List.ofFn s) (by rwa [List.length_ofFn]), smul_comm]

/-! ### Phase equivalence under `combinedFamily` and necessity -/

/-- **Pointwise-normal exact-MPS phase equivalence under `combinedFamily`** (`∏ Z` and `∏ CZ`):
two MPS tensors `A₁, A₂` lie in the same phase if after blocking by `L > 0` and isometric
MPO-intertwining embedding into a normal `ℤ₂ × ℤ₂` MPO representation `(F, fd)`, they are
the endpoint unique ground lines (`N ≥ 2`) of a continuous, uniformly gapped `F`-symmetric
nearest-neighbour interaction path admitting an `MPOPointwiseNormalMPSGroundPath`
(`arXiv:2404.15883`, §§3.4, 6.3; `arXiv:2502.20257`, line 3970; `arXiv:2203.12563v3`, §5). -/
def IsSameCombinedSymmetryPointwiseMPSPhase {D₁ D₂ : ℕ}
    (A₁ : MPSTensor 2 D₁) (A₂ : MPSTensor 2 D₂) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (d : ℕ) (F : GroupFamily (Multiplicative (ZMod 2 × ZMod 2)) (Fin d)),
    F.IsNormalRepresentation ∧
      ∃ (fd : F.FusionData) (E₁ E₂ : Matrix (Fin d) (Fin (2 ^ L)) ℂ),
        IsMPOIntertwiningEmbedding (groupFamilyBlockFin combinedFamily L)
          (fusionDataBlockFin combinedFusionData L) F fd E₁ ∧
        IsMPOIntertwiningEmbedding (groupFamilyBlockFin combinedFamily L)
          (fusionDataBlockFin combinedFusionData L) F fd E₂ ∧
        ∃ (h₀ h₁ : MPOTensor.ChainOperator d 2)
          (P : MPOSymmetricGappedPath F.tensor h₀ h₁),
          Nonempty (MPOPointwiseNormalMPSGroundPath P) ∧
          IsUniqueGroundLine h₀ (rotatePhysical E₁ (tensorBlockFin A₁ L)) ∧
          IsUniqueGroundLine h₁ (rotatePhysical E₂ (tensorBlockFin A₂ L))

/-- Any direct un-embedded blocked pointwise-normal `combinedFamily`-symmetric path witnesses
`IsSameCombinedSymmetryPointwiseMPSPhase`. -/
theorem isSameCombinedSymmetryPointwiseMPSPhase_of_direct_blockFin_path
    {D₁ D₂ L : ℕ} (hL : 0 < L) {A₁ : MPSTensor 2 D₁} {A₂ : MPSTensor 2 D₂}
    {h₀ h₁ : MPOTensor.ChainOperator (2 ^ L) 2}
    (P : MPOSymmetricGappedPath (groupFamilyBlockFin combinedFamily L).tensor h₀ h₁)
    (Q : MPOPointwiseNormalMPSGroundPath P)
    (hEnd₀ : IsUniqueGroundLine h₀ (tensorBlockFin A₁ L))
    (hEnd₁ : IsUniqueGroundLine h₁ (tensorBlockFin A₂ L)) :
    IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂ :=
  ⟨L, hL, 2 ^ L, groupFamilyBlockFin combinedFamily L,
    isNormalRepresentation_blockFin combinedFamily_isNormalRepresentation hL,
    fusionDataBlockFin combinedFusionData L, 1, 1,
    isMPOIntertwiningEmbedding_refl _ _, isMPOIntertwiningEmbedding_refl _ _,
    h₀, h₁, P, ⟨Q⟩, by rwa [rotatePhysical_one], by rwa [rotatePhysical_one]⟩

/-- **Necessity of `IsSameCombinedSymmetryPointwiseMPSPhase`:** if two normal MPS realizations
`A₁, A₂` of split-index symmetric tensors `S₁, S₂` lie in the same combined-symmetry
pointwise-normal exact-MPS phase, then `[ω₁] = [ω₂]` in `H²(ℤ₂ × ℤ₂, ℂˣ)`
(`arXiv:2404.15883`, §6.3; `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, §§4–5). -/
theorem IsSameCombinedSymmetryPointwiseMPSPhase.H2π_eq
    {D₁ D₂ D_A₁ D_A₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N], (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N)
    (hPhase : IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)) := by
  rcases hPhase with
    ⟨L, hL, d, F, hF, fd, E₁, E₂, emb₁, emb₂, h₀, h₁, P, ⟨Q⟩, hEnd₀, hEnd₁⟩
  have : NeZero D_A₁ := ⟨hDA₁.ne'⟩; have : NeZero D_A₂ := ⟨hDA₂.ne'⟩
  have hinv₁ := fixesMPV_combinedFamily_of_eq_simpsState hS₁ hEq₁
  have hinv₂ := fixesMPV_combinedFamily_of_eq_simpsState hS₂ hEq₂
  obtain ⟨ad₁⟩ := GroupFamily.nonempty_actionData hA₁ hDA₁ hinv₁
  obtain ⟨ad₂⟩ := GroupFamily.nonempty_actionData hA₂ hDA₂ hinv₂
  have hA₁L := isNormal_tensorBlockFin hA₁ hL; have hA₂L := isNormal_tensorBlockFin hA₂ hL
  have hinv₁L := fun g ↦ fixesMPV_blockFin (hinv₁ g) hL
  have hinv₂L := fun g ↦ fixesMPV_blockFin (hinv₂ g) hL
  obtain ⟨hinv₁', ad₁', hl₁'⟩ :=
    emb₁.exists_actionData_lSymbol_eq hA₁L hDA₁ hinv₁L (actionDataBlockFin ad₁ L)
  obtain ⟨_, ad₂', hl₂'⟩ :=
    emb₂.exists_actionData_lSymbol_eq hA₂L hDA₂ hinv₂L (actionDataBlockFin ad₂ L)
  have hcob := Q.relative_lSymbol_endpoints_isMulCoboundary₂ hF fd
    (isNormal_rotatePhysical_isometry emb₁.1 hA₁L)
    (isNormal_rotatePhysical_isometry emb₂.1 hA₂L) hEnd₀ hEnd₁ hinv₁' ad₁' ad₂'
  have hzeroL : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ActionData.relative_lSymbol_isMulCocycle₂
        (isNormalRepresentation_blockFin combinedFamily_isNormalRepresentation hL)
        hA₁L hA₂L hDA₁ hDA₂ hinv₁L hinv₂L (fusionDataBlockFin combinedFusionData L)
        (actionDataBlockFin ad₁ L) (actionDataBlockFin ad₂ L))) = 0 := by
    rw [H2π_eq_zero_iff_isMulCoboundary₂]
    convert hcob using 1; funext p; simp only [Pi.div_apply, hl₁' p.1 p.2, hl₂' p.1 p.2]
  rw [relative_lSymbol_blockFin_H2π_eq combinedFamily_isNormalRepresentation
    hA₁ hA₂ hDA₁ hDA₂ hinv₁ hinv₂ combinedFusionData ad₁ ad₂ hL
    (fusionDataBlockFin combinedFusionData L)
    (actionDataBlockFin ad₁ L) (actionDataBlockFin ad₂ L)] at hzeroL
  exact (simps_pair_relativeLSymbol_H2π_eq_zero_iff hD₁ hD₂ hDA₁ hDA₂ hS₁ hS₂ hA₁
    hA₂ hEq₁ hEq₂ combinedFusionData ad₁ ad₂).mp hzeroL

/-! ### Three-site conjugated path assembly -/

private def block3Equiv (d L₀ : ℕ) : Fin ((d ^ L₀) ^ 3) ≃ Fin (d ^ (3 * L₀)) :=
  (blockFinEquiv (d ^ L₀) 3).symm.trans
    ((Equiv.piCongrRight fun _ ↦ (blockFinEquiv d L₀).symm).trans
      ((Kraus.blockConfigEquiv (Fin d) 3 L₀).trans (blockFinEquiv d (3 * L₀))))

private def blockFin3Perm (d L₀ : ℕ) :
    Matrix (Fin ((d ^ L₀) ^ 3)) (Fin (d ^ (3 * L₀))) ℂ :=
  Matrix.of fun i j ↦ if j = block3Equiv d L₀ i then 1 else 0

private lemma rotatePhysical_blockFin3Perm {d D : ℕ} (L₀ : ℕ) (A : MPSTensor d D) :
    rotatePhysical (blockFin3Perm d L₀) (tensorBlockFin A (3 * L₀)) =
      tensorBlockFin (tensorBlockFin A L₀) 3 := funext fun i ↦ by
  simp only [rotatePhysical_apply, blockFin3Perm, Matrix.of_apply]
  rw [Fintype.sum_eq_single (block3Equiv d L₀ i) fun j hj ↦ by simp [hj]]
  simp only [ite_true, one_smul, tensorBlockFin, Kraus.reindexPhysical, block3Equiv,
    Equiv.trans_apply, Equiv.symm_apply_apply, Kraus.block_apply]
  symm
  rw [Kraus.evalWord_reindexPhysical, List.map_ofFn, Kraus.evalWord_block,
    ← Kraus.ofFn_blockConfigEquiv]
  rfl

private lemma submatrix_prod_finCongr_refl' {a b c : ℕ} (M : Matrix (Fin c) (Fin (a * b)) ℂ) :
    M = M.submatrix (finCongr rfl) (finProdFinEquiv.symm.trans
      (((finCongr rfl).prodCongr (finCongr rfl)).trans finProdFinEquiv)) := by
  ext i j; simp [Matrix.submatrix_apply]

private lemma isMPOIntertwiningEmbedding_blockFin3Perm {G : Type} [Group G] {d : ℕ} (L₀ : ℕ)
    (F : GroupFamily G (Fin d)) (fd : F.FusionData) :
    IsMPOIntertwiningEmbedding (groupFamilyBlockFin F (3 * L₀)) (fusionDataBlockFin fd (3 * L₀))
      (groupFamilyBlockFin (groupFamilyBlockFin F L₀) 3)
      (fusionDataBlockFin (fusionDataBlockFin fd L₀) 3) (blockFin3Perm d L₀) := by
  refine ⟨?_, rfl, fun g i j ↦ ?_, fun g h ↦ submatrix_prod_finCongr_refl' (fd.V g h)⟩
  · ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_eq_single ((block3Equiv d L₀).symm a)
      fun k hk ↦ by
        have hne : a ≠ block3Equiv d L₀ k :=
          fun h ↦ hk ((block3Equiv d L₀).symm_apply_eq.mpr h).symm
        simp [blockFin3Perm, hne]]
    simp only [blockFin3Perm, Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.apply_symm_apply,
      ite_true, star_one, one_mul]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  · simp only [blockFin3Perm, Matrix.of_apply]
    rw [Fintype.sum_eq_single ((block3Equiv d L₀).symm j) fun k hk ↦ by
      have hne : j ≠ block3Equiv d L₀ k :=
        fun h ↦ hk ((block3Equiv d L₀).symm_apply_eq.mpr h).symm
      simp [hne],
      Fintype.sum_eq_single (block3Equiv d L₀ i) fun k hk ↦ by simp [hk]]
    simp only [Equiv.apply_symm_apply, ite_true, groupFamilyBlockFin,
      Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply,
      MPOTensor.blockOp_apply_eq_evalWord]
    have hEq := MPOTensor.evalWord_blockOp_ofFn (F.tensor g) L₀ 3
      (fun r ↦ (blockFinEquiv d L₀).symm ((blockFinEquiv (d ^ L₀) 3).symm i r))
      (fun r ↦ (blockFinEquiv d L₀).symm
        ((blockFinEquiv (d ^ L₀) 3).symm ((block3Equiv d L₀).symm j) r))
    have hL : MPOTensor.evalWord (Kraus.reindexPhysical
          (Prod.map (blockFinEquiv d L₀).symm (blockFinEquiv d L₀).symm)
          ((F.tensor g).blockOp L₀))
        (List.ofFn ((blockFinEquiv (d ^ L₀) 3).symm i))
        (List.ofFn ((blockFinEquiv (d ^ L₀) 3).symm ((block3Equiv d L₀).symm j))) =
        MPOTensor.evalWord ((F.tensor g).blockOp L₀)
          (List.ofFn fun r ↦ (blockFinEquiv d L₀).symm ((blockFinEquiv (d ^ L₀) 3).symm i r))
          (List.ofFn fun r ↦ (blockFinEquiv d L₀).symm
            ((blockFinEquiv (d ^ L₀) 3).symm ((block3Equiv d L₀).symm j) r)) := by
      rw [← kraus_evalWord_ofFn_pair, ← kraus_evalWord_ofFn_pair,
        Kraus.evalWord_reindexPhysical, List.map_ofFn]; rfl
    have hR : (blockFinEquiv d (3 * L₀)).symm (block3Equiv d L₀ i) =
        Kraus.blockConfigEquiv (Fin d) 3 L₀ fun r ↦
          (blockFinEquiv d L₀).symm ((blockFinEquiv (d ^ L₀) 3).symm i r) := by
      simp [block3Equiv]; rfl
    have hR2 : (blockFinEquiv d (3 * L₀)).symm j =
        Kraus.blockConfigEquiv (Fin d) 3 L₀ fun r ↦
          (blockFinEquiv d L₀).symm
            ((blockFinEquiv (d ^ L₀) 3).symm ((block3Equiv d L₀).symm j) r) := by
      simp [block3Equiv]
    rw [hL, hEq, ← hR, ← hR2]; ext a b; rfl

private lemma ker_sub_eq_groundSpace {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (E : ℝ) :
    LinearMap.ker (Matrix.toEuclideanLin (H - (E : ℂ) • 1)) = ManyBody.groundSpace H E := by
  ext ψ; rw [LinearMap.mem_ker, ManyBody.mem_groundSpace_iff, map_sub,
    LinearEquiv.map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, sub_eq_zero]

private lemma uniqueGroundLine_edgeConj3 {m D D' : ℕ} (ed : EdgeMPUData m)
    {h : MPOTensor.ChainOperator m 2} {A : MPSTensor m D} {B : MPSTensor (m ^ 3) D'}
    (hLine : ∀ (N : ℕ) (_ : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
      (E : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian ∧
      (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian, E ≤ z.re) ∧
      LinearMap.ker (Matrix.toEuclideanLin
        ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) =
        Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin m) → ℂ)).symm (mpv A)})
    (hB : ∀ (N : ℕ) [NeZero N] (_ : 2 ≤ N), haveI : NeZero (N * 3) := ⟨by omega⟩;
      Submodule.span ℂ {(mpv B : (Fin N → Fin (m ^ 3)) → ℂ)} =
        Submodule.span ℂ {fun σ ↦
          (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ mpv A) (chain3Equiv m N σ)}) :
    IsUniqueGroundLine (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h) B := fun N h2N ↦ by
  have : NeZero N := ⟨by omega⟩; have : NeZero (N * 3) := ⟨by omega⟩
  obtain ⟨E, hEmem, hEmin, hker⟩ := hLine (N * 3) (by omega)
  let H := (Interaction.translationInvariant (N * 3) h).hamiltonian
  let U := mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3)
  have hU : U ∈ Matrix.unitaryGroup (Fin (N * 3) → Fin m) ℂ :=
    mpo_edgeMPU_mem_unitaryGroup (by omega) ed
  let e := chain3Equiv m N
  have hHam : (Interaction.translationInvariant N (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h)).hamiltonian =
      ((1 / 3 : ℝ) : ℂ) • ((U * H * Uᴴ).submatrix e e) := hamiltonian_edgeConj3 h2N ed h
  have hspec_iff (z : ℂ) :
      z ∈ spectrum ℂ (((1 / 3 : ℝ) : ℂ) • ((U * H * Uᴴ).submatrix e e)) ↔
        (3 : ℂ) * z ∈ spectrum ℂ H := by
    have h1 : z ∈ spectrum ℂ (((1 / 3 : ℝ) : ℂ) • ((U * H * Uᴴ).submatrix e e)) ↔
        (3 : ℂ) * z ∈ spectrum ℂ ((U * H * Uᴴ).submatrix e e) := by
      rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum,
        ← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum,
        Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
      have hz : z = ((1 / 3 : ℝ) : ℂ) * ((3 : ℂ) * z) := by push_cast; ring
      conv_lhs => rw [hz]
      rw [ManyBody.eigenspace_toEuclideanLin_smul (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    have h2 : (3 : ℂ) * z ∈ spectrum ℂ ((U * H * Uᴴ).submatrix e e) ↔
        (3 : ℂ) * z ∈ spectrum ℂ (U * H * Uᴴ) := by
      have : (U * H * Uᴴ).submatrix e e =
          Matrix.reindexAlgEquiv ℂ ℂ e.symm (U * H * Uᴴ) := rfl
      rw [this, AlgEquiv.spectrum_eq]
    have h3 : (3 : ℂ) * z ∈ spectrum ℂ (U * H * Uᴴ) ↔
        (3 : ℂ) * z ∈ spectrum ℂ H := by
      have : U * H * Uᴴ = (Unitary.conjStarAlgAut ℂ _ ⟨U, hU⟩).toAlgEquiv H := by
        simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      rw [this, AlgEquiv.spectrum_eq]
    exact h1.trans (h2.trans h3)
  refine ⟨(1 / 3 : ℝ) * E, ?_, ?_, ?_⟩
  · rw [hHam, hspec_iff]; convert hEmem using 1; push_cast; ring
  · intro z hz; rw [hHam, hspec_iff] at hz
    have hle := hEmin ((3 : ℂ) * z) hz
    have hre : ((3 : ℂ) * z).re = 3 * z.re := by simp
    linarith
  · rw [ker_sub_eq_groundSpace, hHam,
      ManyBody.groundSpace_smul (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    rw [ker_sub_eq_groundSpace] at hker
    have h1 := ManyBody.groundSpace_unitary_conj_eq_span hU hker
    have h2 := ManyBody.groundSpace_submatrix_eq_span e h1
    rw [h2]
    have hvec : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
        (Matrix.toEuclideanLin U ((WithLp.linearEquiv 2 ℂ _).symm (mpv A))) =
        (WithLp.linearEquiv 2 ℂ _).symm (fun σ ↦ (U *ᵥ mpv A) (e σ)) := by
      apply WithLp.ofLp_injective 2; funext σ
      simp [LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.toLpLin_apply]
    rw [hvec]
    have hmap := congrArg
      (Submodule.map (WithLp.linearEquiv 2 ℂ ((Fin N → Fin (m ^ 3)) → ℂ)).symm.toLinearMap)
      (hB N h2N).symm
    simpa only [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap] using hmap

private lemma mpo_edgeMPU_eq_sum_piKronecker {d M : ℕ} [NeZero M]
    (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) :
    mpo (edgeMPU Q₀ Q₁ Φ) M =
      ∑ l : Fin M → Fin 2, Matrix.piKronecker
        (fun k ↦ (if l k = 0 then 1 else Φ) * (if l (k + 1) = 0 then Q₀ else Q₁)) := by
  ext σ τ; rw [mpo_apply_eq_sum_cyclic, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.piKronecker_apply]
    exact Finset.prod_congr rfl fun k _ ↦ edgeMPU_apply Q₀ Q₁ Φ _ _ _ _

private lemma mpo_edgeMPU_mul_piKronecker {m d' M : ℕ} [NeZero M]
    {Q₀ Q₁ Φ : Matrix (Fin m) (Fin m) ℂ} {Q₀' Q₁' Φ' : Matrix (Fin d') (Fin d') ℂ}
    {E0 : Matrix (Fin m) (Fin d') ℂ}
    (hQ₀ : Q₀ * E0 = E0 * Q₀') (hQ₁ : Q₁ * E0 = E0 * Q₁') (hΦ : Φ * E0 = E0 * Φ') :
    mpo (edgeMPU Q₀ Q₁ Φ) M * Matrix.piKronecker (fun _ : Fin M ↦ E0) =
      Matrix.piKronecker (fun _ : Fin M ↦ E0) * mpo (edgeMPU Q₀' Q₁' Φ') M := by
  rw [mpo_edgeMPU_eq_sum_piKronecker, mpo_edgeMPU_eq_sum_piKronecker,
    Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext k
  have hfactor (a b : Fin 2) :
      ((if a = 0 then 1 else Φ) * (if b = 0 then Q₀ else Q₁)) * E0 =
      E0 * ((if a = 0 then 1 else Φ') * (if b = 0 then Q₀' else Q₁')) := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, ↓reduceIte, Matrix.one_mul]
    · exact hQ₀
    · exact hQ₁
    · rw [Matrix.mul_assoc, hQ₀, ← Matrix.mul_assoc, hΦ, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hQ₁, ← Matrix.mul_assoc, hΦ, Matrix.mul_assoc]
  exact hfactor (l k) (l (k + 1))

private def buildEdgeConj3Path {L₀ m : ℕ} (hL₀ : 0 < L₀)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ)
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    {h₀ h₁ : MPOTensor.ChainOperator m 2}
    (P : SymmetricGappedInteractionPath U h₀ h₁) :
    MPOSymmetricGappedPath (groupFamilyBlockFin (extFamily hL₀ E₁ E₂ U) 3).tensor
      (edgeConj3 (extEdgeData hL₀ hE₁ hE₂ horth).Q₀ (extEdgeData hL₀ hE₁ hE₂ horth).Q₁
        (extEdgeData hL₀ hE₁ hE₂ horth).Φ h₀)
      (edgeConj3 (extEdgeData hL₀ hE₁ hE₂ horth).Q₀ (extEdgeData hL₀ hE₁ hE₂ horth).Q₁
        (extEdgeData hL₀ hE₁ hE₂ horth).Φ h₁) where
  interaction γ := edgeConj3 (extEdgeData hL₀ hE₁ hE₂ horth).Q₀
    (extEdgeData hL₀ hE₁ hE₂ horth).Q₁ (extEdgeData hL₀ hE₁ hE₂ horth).Φ (P.interaction γ)
  interaction_zero := by rw [P.interaction_zero]
  interaction_one := by rw [P.interaction_one]
  hermitian γ hγ := edgeConj3_isHermitian _ _ _ (P.hermitian γ hγ)
  norm_le_one γ hγ :=
    (norm_edgeConj3_le (extEdgeData hL₀ hE₁ hE₂ horth) _).trans (P.norm_le_one γ hγ)
  continuous := (continuous_edgeConj3 _ _ _).comp_continuousOn P.continuous
  gap := by
    obtain ⟨δ, hδ, hgap⟩ := P.gap
    refine ⟨(1 / 3 : ℝ) * δ, by positivity, fun γ hγ N h2N ↦ ?_⟩
    have : NeZero N := ⟨by omega⟩; have : NeZero (N * 3) := ⟨by omega⟩
    obtain ⟨E, hEg⟩ := hgap γ hγ (N * 3) (by omega)
    refine ⟨(1 / 3 : ℝ) * E, ?_⟩
    rw [hamiltonian_edgeConj3 h2N (extEdgeData hL₀ hE₁ hE₂ horth)]
    refine ManyBody.IsGapped.smul (by positivity) ?_
    rw [ManyBody.isGapped_submatrix_iff, ManyBody.isGapped_unitary_conj_iff
      (mpo_edgeMPU_mem_unitaryGroup (by omega) (extEdgeData hL₀ hE₁ hE₂ horth))]
    exact hEg
  symmetric γ hγ g N h2N := by
    let ed := extEdgeData hL₀ hE₁ hE₂ horth
    have : NeZero N := ⟨by omega⟩; have : NeZero (N * 3) := ⟨by omega⟩
    have hmpo_blk : mpo ((groupFamilyBlockFin (extFamily hL₀ E₁ E₂ U) 3).tensor g) N =
        (mpo ((extFamily hL₀ E₁ E₂ U).tensor g) (N * 3)).submatrix
          (chain3Equiv m N) (chain3Equiv m N) := by
      simp only [groupFamilyBlockFin, mpo_reindexPhysical_prodCongr, mpo_blockOp,
        Matrix.reindex_apply, Matrix.submatrix_submatrix]; rfl
    rw [hamiltonian_edgeConj3 h2N ed, hmpo_blk,
      mpo_extFamily_eq_conj hL₀ (by omega) hE₁ hE₂ horth U hCov₁ hCov₂ g]
    have hU := mpo_edgeMPU_mem_unitaryGroup (M := N * 3) (by omega) ed
    have hUL : (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3))ᴴ *
        mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hsym := P.symmetric γ hγ g (N * 3) (by omega)
    let M := mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3)
    let H := (Interaction.translationInvariant (N * 3) (P.interaction γ)).hamiltonian
    let V := Matrix.piKronecker (fun _ : Fin (N * 3) ↦ (U g).val)
    have hsym' : H * V = V * H := hsym.eq
    have hcomm : Commute (M * H * Mᴴ) (M * V * Mᴴ) := by
      change (M * H * Mᴴ) * (M * V * Mᴴ) = (M * V * Mᴴ) * (M * H * Mᴴ)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Mᴴ M (V * Mᴴ), ← Matrix.mul_assoc Mᴴ M (H * Mᴴ),
        hUL, Matrix.one_mul, Matrix.one_mul, ← Matrix.mul_assoc H V,
        ← Matrix.mul_assoc V H, hsym']
    change ((1 / 3 : ℝ) : ℂ) • _ * _ = _ * ((1 / 3 : ℝ) : ℂ) • _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hcomm.eq]

private def buildEdgeConj3GroundPath {L₀ m : ℕ} (hL₀ : 0 < L₀)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ)
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    {h₀ h₁ : MPOTensor.ChainOperator m 2}
    (P : SymmetricGappedInteractionPath U h₀ h₁) (Q : ExactMPSGroundPath P) :
    MPOPointwiseNormalMPSGroundPath
      (buildEdgeConj3Path hL₀ U E₁ E₂ hE₁ hE₂ horth hCov₁ hCov₂ P) where
  bondDimension := 2 * Q.bondDimension
  bondDimension_pos := by have := Q.bondDimension_pos; omega
  normal_ground_line γ hγ := by
    let ed := extEdgeData hL₀ hE₁ hE₂ horth
    obtain ⟨D, hD, hDle, C, hCinj, hCray⟩ := Q.injective_representative γ hγ
    have hCnorm : Kraus.IsNormal C :=
      ⟨1, Nat.zero_lt_one, Kraus.isNBlkInjective_one_of_isInjective hCinj⟩
    obtain ⟨D', hD', hD'le, C', hC'norm, hC'mpv⟩ :=
      exists_normal_actTensor_edgeMPU hD hCnorm ed
    refine ⟨D', hD', by omega, tensorBlockFin C' 3,
      isNormal_tensorBlockFin hC'norm (by decide), ?_⟩
    refine uniqueGroundLine_edgeConj3 ed (Q.ground_line γ hγ) fun N _ h2N ↦ ?_
    have : NeZero (N * 3) := ⟨by omega⟩
    have hvec : (mpv (tensorBlockFin C' 3) : (Fin N → Fin (m ^ 3)) → ℂ) =
        fun σ ↦
          (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ mpv C) (chain3Equiv m N σ) := by
      funext σ
      have h1 : mpv (tensorBlockFin C' 3) σ = mpv C' (chain3Equiv m N σ) := by
        simp only [tensorBlockFin, mpv, coeff, Kraus.evalWord_reindexPhysical, List.map_ofFn,
          Kraus.evalWord_block, ← Kraus.ofFn_blockConfigEquiv]; rfl
      rw [h1, hC'mpv (N * 3) (by omega), mpo_mulVec_mpv]
    rw [hvec]
    let Llin : ((Fin (N * 3) → Fin m) → ℂ) →ₗ[ℂ] ((Fin N → Fin (m ^ 3)) → ℂ) :=
      { toFun := fun v σ ↦ (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ v) (chain3Equiv m N σ)
        map_add' := fun u v ↦ funext fun σ ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ funext fun σ ↦ by simp [Matrix.mulVec_smul] }
    have hmap := congrArg (Submodule.map Llin) (hCray (N * 3) (by omega)).symm
    simpa only [Submodule.map_span, Set.image_singleton, Llin, LinearMap.coe_mk,
      AddHom.coe_mk] using hmap

private lemma buildEdgeConj3Endpoint {L₀ m D_A D_B D_Q : ℕ} (hL₀ : 0 < L₀)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    {h : MPOTensor.ChainOperator m 2} {T : MPSTensor m D_Q}
    (hGround : IsUniqueGroundLine h T)
    {A : MPSTensor 2 D_A} {B : MPSTensor 4 D_B}
    (hB_mpv : ∀ M : ℕ, 0 < M → (mpv B : (Fin M → Fin 4) → ℂ) =
      mpv (actTensor toffoliMPU (rotatePhysical ancEmbed A)))
    {E0 : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ} (hE0 : E0 = E₁ ∨ E0 = E₂)
    (hRay : SamePositiveMpvRay T (rotatePhysical E0 (tensorBlockFin B L₀))) :
    IsUniqueGroundLine
      (edgeConj3 (extEdgeData hL₀ hE₁ hE₂ horth).Q₀ (extEdgeData hL₀ hE₁ hE₂ horth).Q₁
        (extEdgeData hL₀ hE₁ hE₂ horth).Φ h)
      (rotatePhysical (blockKronFin 3 (E0 * (blockTint L₀ * blockKronFin L₀ ancEmbed)) *
        blockFin3Perm 2 L₀) (tensorBlockFin A (3 * L₀))) := by
  let ed := extEdgeData hL₀ hE₁ hE₂ horth
  have hE0_ext (X : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ) (c : ℂ) :
      extOp E₁ E₂ X c * E0 = E0 * X := by
    rcases hE0 with rfl | rfl
    · exact (extOp_mul_emb hE₁ hE₂ horth X c).1
    · exact (extOp_mul_emb hE₁ hE₂ horth X c).2
  refine uniqueGroundLine_edgeConj3 ed hGround fun N _ h2N ↦ ?_
  have : NeZero (N * 3) := ⟨by omega⟩
  have hmpo_inter : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *
        Matrix.piKronecker (fun _ : Fin (N * 3) ↦ E0) =
      Matrix.piKronecker (fun _ : Fin (N * 3) ↦ E0) *
        mpo (edgeMPU (blockQ₀ hL₀) (blockQ₁ hL₀) (blockΦ hL₀)) (N * 3) :=
    mpo_edgeMPU_mul_piKronecker (hE0_ext _ _) (hE0_ext _ _) (hE0_ext _ _)
  have hvec : (mpv (rotatePhysical (blockKronFin 3 (E0 * (blockTint L₀ * blockKronFin L₀ ancEmbed))
        * blockFin3Perm 2 L₀) (tensorBlockFin A (3 * L₀))) : (Fin N → Fin (m ^ 3)) → ℂ) =
      fun σ ↦ (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ
        mpv (rotatePhysical E0 (tensorBlockFin B L₀))) (chain3Equiv m N σ) := by
    have hact : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ
          mpv (rotatePhysical E0 (tensorBlockFin B L₀)) =
        mpv (rotatePhysical (E0 * (blockTint L₀ * blockKronFin L₀ ancEmbed))
          (tensorBlockFin A L₀)) := by
      rw [mpv_rotatePhysical_eq_piKronecker_mulVec, Matrix.mulVec_mulVec, hmpo_inter,
        ← Matrix.mulVec_mulVec, mpo_toffoli_blockFin_mulVec hL₀ (by omega) hB_mpv,
        mpv_rotatePhysical_eq_piKronecker_mulVec, mpv_rotatePhysical_eq_piKronecker_mulVec,
        Matrix.mulVec_mulVec, Matrix.piKronecker_mul]
    rw [hact]; funext σ
    rw [← MPSTensor.rotatePhysical_rotatePhysical, rotatePhysical_blockFin3Perm,
      ← tensorBlockFin_rotatePhysical]
    simp only [tensorBlockFin, mpv, coeff, Kraus.evalWord_reindexPhysical, List.map_ofFn,
      Kraus.evalWord_block, ← Kraus.ofFn_blockConfigEquiv]; rfl
  rw [hvec]
  let Llin : ((Fin (N * 3) → Fin m) → ℂ) →ₗ[ℂ] ((Fin N → Fin (m ^ 3)) → ℂ) :=
    { toFun := fun v σ ↦ (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *ᵥ v) (chain3Equiv m N σ)
      map_add' := fun u v ↦ funext fun σ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ funext fun σ ↦ by simp [Matrix.mulVec_smul] }
  have hmap := congrArg (Submodule.map Llin) (hRay (N * 3) (by omega)).symm
  simpa only [Submodule.map_span, Set.image_singleton, Llin, LinearMap.coe_mk,
    AddHom.coe_mk] using hmap

private theorem buildCombinedPath {L₀ m D_A₁ D_A₂ D_B₁ D_B₂ : ℕ} (hL₀ : 0 < L₀)
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    {B₁ : MPSTensor 4 D_B₁} {B₂ : MPSTensor 4 D_B₂}
    (hB₁_mpv : ∀ M : ℕ, 0 < M → (mpv B₁ : (Fin M → Fin 4) → ℂ) =
      mpv (actTensor toffoliMPU (rotatePhysical ancEmbed A₁)))
    (hB₂_mpv : ∀ M : ℕ, 0 < M → (mpv B₂ : (Fin M → Fin 4) → ℂ) =
      mpv (actTensor toffoliMPU (rotatePhysical ancEmbed A₂)))
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ)
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    {h₀ h₁ : MPOTensor.ChainOperator m 2}
    (P : SymmetricGappedInteractionPath U h₀ h₁) (Q : ExactMPSGroundPath P)
    (hQ₀ : SamePositiveMpvRay (Q.tensor 0) (rotatePhysical E₁ (tensorBlockFin B₁ L₀)))
    (hQ₁ : SamePositiveMpvRay (Q.tensor 1) (rotatePhysical E₂ (tensorBlockFin B₂ L₀))) :
    IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂ := by
  let ed := extEdgeData hL₀ hE₁ hE₂ horth
  let F := extFamily hL₀ E₁ E₂ U
  let fd := extFusionData hL₀ hE₁ hE₂ horth U hCov₁ hCov₂
  have hF := extFamily_isNormalRepresentation hL₀ hE₁ hE₂ horth U hCov₁ hCov₂
  let Eblk := blockTint L₀ * blockKronFin L₀ ancEmbed
  have hemb₁ : IsMPOIntertwiningEmbedding (groupFamilyBlockFin combinedFamily (3 * L₀))
      (fusionDataBlockFin combinedFusionData (3 * L₀)) (groupFamilyBlockFin F 3)
      (fusionDataBlockFin fd 3) (blockKronFin 3 (E₁ * Eblk) * blockFin3Perm 2 L₀) :=
    isMPOIntertwiningEmbedding_comp
      (isMPOIntertwiningEmbedding_blockFin
        (isMPOIntertwiningEmbedding_extFamily hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ E₁ (Or.inl rfl)))
      (isMPOIntertwiningEmbedding_blockFin3Perm L₀ combinedFamily combinedFusionData)
  have hemb₂ : IsMPOIntertwiningEmbedding (groupFamilyBlockFin combinedFamily (3 * L₀))
      (fusionDataBlockFin combinedFusionData (3 * L₀)) (groupFamilyBlockFin F 3)
      (fusionDataBlockFin fd 3) (blockKronFin 3 (E₂ * Eblk) * blockFin3Perm 2 L₀) :=
    isMPOIntertwiningEmbedding_comp
      (isMPOIntertwiningEmbedding_blockFin
        (isMPOIntertwiningEmbedding_extFamily hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ E₂ (Or.inr rfl)))
      (isMPOIntertwiningEmbedding_blockFin3Perm L₀ combinedFamily combinedFusionData)
  refine ⟨3 * L₀, by omega, m ^ 3, groupFamilyBlockFin F 3,
    isNormalRepresentation_blockFin hF (by decide), fusionDataBlockFin fd 3,
    blockKronFin 3 (E₁ * Eblk) * blockFin3Perm 2 L₀,
    blockKronFin 3 (E₂ * Eblk) * blockFin3Perm 2 L₀,
    hemb₁, hemb₂, edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h₀, edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h₁,
    buildEdgeConj3Path hL₀ U E₁ E₂ hE₁ hE₂ horth hCov₁ hCov₂ P,
    ⟨buildEdgeConj3GroundPath hL₀ U E₁ E₂ hE₁ hE₂ horth hCov₁ hCov₂ P Q⟩, ?_, ?_⟩
  · exact buildEdgeConj3Endpoint hL₀ hE₁ hE₂ horth
      (by simpa only [P.interaction_zero] using Q.ground_line 0 (Set.left_mem_Icc.mpr zero_le_one))
      hB₁_mpv (Or.inl rfl) hQ₀
  · exact buildEdgeConj3Endpoint hL₀ hE₁ hE₂ horth
      (by simpa only [P.interaction_one] using Q.ground_line 1 (Set.right_mem_Icc.mpr zero_le_one))
      hB₂_mpv (Or.inr rfl) hQ₁

/-! ### Main converse, two-way classification, and binary phase theorem -/

/-- **Converse of `IsSameCombinedSymmetryPointwiseMPSPhase`:** any two normal MPS realizations
`A₁, A₂` of split-index symmetric tensors `S₁, S₂` with equal class `[ω₁] = [ω₂]`
in `H²(ℤ₂ × ℤ₂, ℂˣ)` lie in the same combined-symmetry pointwise-normal exact-MPS phase
(`arXiv:2404.15883`, §§3.4, 6.3; `arXiv:2502.20257`, line 3970; `arXiv:1010.3732`, §II.F.2). -/
theorem IsSameCombinedSymmetryPointwiseMPSPhase.of_simps_H2π_eq
    {D₁ D₂ D_A₁ D_A₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N], (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N)
    (hCoh : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂))) :
    IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂ := by
  obtain ⟨D_B₁, hDB₁, _, B₁, hB₁_norm, hB₁_mpv⟩ :=
    exists_normal_actTensor_edgeMPU hDA₁
      (isNormal_rotatePhysical_isometry ancEmbed_isometry hA₁) toffoliEdgeData
  obtain ⟨D_B₂, hDB₂, _, B₂, hB₂_norm, hB₂_mpv⟩ :=
    exists_normal_actTensor_edgeMPU hDA₂
      (isNormal_rotatePhysical_isometry ancEmbed_isometry hA₂) toffoliEdgeData
  have : NeZero D_B₁ := ⟨hDB₁.ne'⟩; have : NeZero D_B₂ := ⟨hDB₂.ne'⟩
  obtain ⟨L₀, hL₀, hInj₁_blk, hInj₂_blk⟩ :=
    MPSTensor.exists_common_block_isInjective_two_of_isNormal
      (blocksA := fun _ : Fin 1 ↦ B₁) (blocksB := fun _ : Fin 1 ↦ B₂)
      (fun _ ↦ hB₁_norm) (fun _ ↦ hB₂_norm)
  have hInj₁ : Kraus.IsInjective (tensorBlockFin B₁ L₀) :=
    (MPSTensor.isInjective_reindexPhysical_equiv (blockFinEquiv 4 L₀).symm _).mpr (hInj₁_blk 0)
  have hInj₂ : Kraus.IsInjective (tensorBlockFin B₂ L₀) :=
    (MPSTensor.isInjective_reindexPhysical_equiv (blockFinEquiv 4 L₀).symm _).mpr (hInj₂_blk 0)
  obtain ⟨ω₁', ρ₁', hρ₁', hClass₁'⟩ :=
    exists_disentangled_injective_rep hD₁ hDB₁ hL₀ hS₁ hEq₁ hB₁_mpv hInj₁
  obtain ⟨ω₂', ρ₂', hρ₂', hClass₂'⟩ :=
    exists_disentangled_injective_rep hD₂ hDB₂ hL₀ hS₂ hEq₂ hB₂_mpv hInj₂
  obtain ⟨P₁, c₁, η₁, σ₁, hc₁, hG₁,
      hP₁_inj, hClassP₁, hσ₁_unit, hCovP₁⟩ :=
    MPSTensor.exists_unitary_covariant_preparation_with_virtual_class
      (tensorBlockFin B₁ L₀) hInj₁ (onsiteZ2SqBlock L₀) ρ₁' hρ₁'
  obtain ⟨P₂, c₂, η₂, σ₂, hc₂, hG₂,
      hP₂_inj, hClassP₂, hσ₂_unit, hCovP₂⟩ :=
    MPSTensor.exists_unitary_covariant_preparation_with_virtual_class
      (tensorBlockFin B₂ L₀) hInj₂ (onsiteZ2SqBlock L₀) ρ₂' hρ₂'
  have hCohP : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep σ₂ (NeZero.pos D_B₂))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep σ₁ (NeZero.pos D_B₁))) :=
    hClassP₂.trans (hClass₂'.trans (hCoh.symm.trans (hClass₁'.symm.trans hClassP₁.symm)))
  obtain ⟨σ₂', φ, hσ₂'_unit, hX₂⟩ :=
    TNLean.MPS.Symmetry.exists_unitary_rephase_of_unitary_cohomologous
      σ₁ σ₂ hσ₁_unit hσ₂_unit hCohP
  have hCovP₂' := MPSTensor.rotatePhysical_covariance_of_circle_rephase σ₂ σ₂' φ hX₂
    (onsiteZ2SqBlock L₀) P₂ hCovP₂
  let U₀ := onsiteZ2SqBlock L₀
  let P := MPSTensor.commonPhysicalInjectiveGappedPath
    σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₁ hP₁_inj P₂ hP₂_inj hCovP₁ hCovP₂'
  let Q := MPSTensor.commonPhysicalInjectiveExactMPSGroundPath
    σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₁ hP₁_inj P₂ hP₂_inj hCovP₁ hCovP₂'
  let E₁ := MPSTensor.commonPhysicalEmbeddingLeft (4 ^ L₀) D_B₂ P₁
  let E₂ := MPSTensor.commonPhysicalEmbeddingRight (4 ^ L₀) D_B₁ P₂
  have hMat₁ (g) : (U₀ g : Matrix _ _ ℂ) * physicalMatrix P₁ =
      physicalMatrix P₁ * sptKron (sptGauge σ₁ g) :=
    MPSTensor.physicalMatrix_mul_eq_sptKron_of_unitary_covariance P₁ (U₀ g) (sptGauge σ₁ g)
      (hσ₁_unit g⁻¹) (hCovP₁ g)
  have hMat₂ (g) : (U₀ g : Matrix _ _ ℂ) * physicalMatrix P₂ =
      physicalMatrix P₂ * sptKron (sptGauge σ₂' g) :=
    MPSTensor.physicalMatrix_mul_eq_sptKron_of_unitary_covariance P₂ (U₀ g) (sptGauge σ₂' g)
      (hσ₂'_unit g⁻¹) (hCovP₂' g)
  let Lpath := MPSTensor.commonPhysicalLeftPolarExactMPSGroundPath
    σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₁ hP₁_inj hCovP₁
  let Mpath := MPSTensor.commonPhysicalCanonicalFixedPointExactMPSGroundPath
    σ₁ σ₂' hDB₁ hDB₂ hσ₁_unit hσ₂'_unit U₀ U₀
  let Rpath := MPSTensor.commonPhysicalRightPolarExactMPSGroundPath
    σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₂ hP₂_inj hCovP₂'
  have hLM : HEq (Lpath.tensor 0) (Mpath.tensor 0) := heq_of_eq
    ((MPSTensor.commonPhysicalLeftPolarExactMPSGroundPath_tensor_zero
        σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₁ hP₁_inj hCovP₁).trans
      (MPSTensor.commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_zero
        σ₁ σ₂' hDB₁ hDB₂ hσ₁_unit hσ₂'_unit U₀ U₀).symm)
  have hMR : HEq (Mpath.tensor 1) (Rpath.tensor 0) := heq_of_eq
    ((MPSTensor.commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_one
        σ₁ σ₂' hDB₁ hDB₂ hσ₁_unit hσ₂'_unit U₀ U₀).trans
      (MPSTensor.commonPhysicalRightPolarExactMPSGroundPath_tensor_zero
        σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ P₂ hP₂_inj hCovP₂').symm)
  have hQ₀_P : SamePositiveMpvRay (Q.tensor 0) (rotatePhysical E₁ P₁) := by
    have h0 : Q.tensor 0 = Lpath.tensor 1 :=
      eq_of_heq (MPSTensor.ExactMPSGroundPath.reverseTransTrans_tensor_zero Lpath Mpath Rpath
        rfl rfl hLM hMR)
    rw [h0]
    exact MPSTensor.commonPhysicalLeftPolarExactMPSGroundPath_samePositiveMpvRay_one σ₁ σ₂'
      hσ₁_unit hσ₂'_unit U₀ U₀ P₁ hP₁_inj hCovP₁
  have hQ₁_P : SamePositiveMpvRay (Q.tensor 1) (rotatePhysical E₂ P₂) := by
    have h1 : Q.tensor 1 = Rpath.tensor 1 :=
      eq_of_heq (MPSTensor.ExactMPSGroundPath.reverseTransTrans_tensor_one Lpath Mpath Rpath
        rfl rfl hLM hMR)
    rw [h1]
    exact MPSTensor.commonPhysicalRightPolarExactMPSGroundPath_samePositiveMpvRay_one σ₁ σ₂'
      hσ₁_unit hσ₂'_unit U₀ U₀ P₂ hP₂_inj hCovP₂'
  have hRay₀ : SamePositiveMpvRay (Q.tensor 0) (rotatePhysical E₁ (tensorBlockFin B₁ L₀)) :=
    hQ₀_P.trans (MPSTensor.samePositiveMpvRay_of_smul_gaugeEquiv c₁ hc₁
      (by simpa only [MPSTensor.rotatePhysical_smul] using hG₁.rotatePhysical E₁)).symm
  have hRay₁ : SamePositiveMpvRay (Q.tensor 1) (rotatePhysical E₂ (tensorBlockFin B₂ L₀)) :=
    hQ₁_P.trans (MPSTensor.samePositiveMpvRay_of_smul_gaugeEquiv c₂ hc₂
      (by simpa only [MPSTensor.rotatePhysical_smul] using hG₂.rotatePhysical E₂)).symm
  exact buildCombinedPath hL₀ hB₁_mpv hB₂_mpv
    (MPSTensor.commonSptPhysicalAction σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀) E₁ E₂
    (MPSTensor.commonPhysicalEmbeddingLeft_isometry (4 ^ L₀) D_B₂ hP₁_inj)
    (MPSTensor.commonPhysicalEmbeddingRight_isometry (4 ^ L₀) D_B₁ hP₂_inj)
    (MPSTensor.commonPhysicalEmbeddingLeft_conjTranspose_mul_right_eq_zero P₁ P₂)
    (fun g ↦ MPSTensor.commonPhysicalEmbeddingLeft_intertwiner
      σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ hP₁_inj g (hMat₁ g))
    (fun g ↦ MPSTensor.commonPhysicalEmbeddingRight_intertwiner
      σ₁ σ₂' hσ₁_unit hσ₂'_unit U₀ U₀ hP₂_inj g (hMat₂ g))
    P Q hRay₀ hRay₁

/-- **Two-way phase classification of normal `ℤ₂ × ℤ₂` split-index MPS:** two normal MPS
realizations `A₁, A₂` of split-index symmetric tensors `S₁, S₂` lie in the same
combined-symmetry pointwise-normal exact-MPS phase if and only if `[ω₁] = [ω₂]` in
`H²(ℤ₂ × ℤ₂, ℂˣ)` (`arXiv:2404.15883`, §§3.4, 6.3; `arXiv:2502.20257`, line 3970). -/
theorem simps_isSameCombinedSymmetryPointwiseMPSPhase_iff
    {D₁ D₂ D_A₁ D_A₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁}
    {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N],
      (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N) :
    IsSameCombinedSymmetryPointwiseMPSPhase A₁ A₂ ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)) :=
  ⟨IsSameCombinedSymmetryPointwiseMPSPhase.H2π_eq
      hD₁ hD₂ hDA₁ hDA₂ hS₁ hS₂ hA₁ hA₂ hEq₁ hEq₂,
   IsSameCombinedSymmetryPointwiseMPSPhase.of_simps_H2π_eq
      hD₁ hD₂ hDA₁ hDA₂ hS₁ hS₂ hA₁ hA₂ hEq₁ hEq₂⟩

private def zeroSimpsTensor (a b : Fin 2) : Matrix (Fin 1) (Fin 1) ℂ :=
  if a = 0 ∧ b = 0 then 1 else 0

private def trivialZMod2SqProjRep :
    ProjectiveRepresentation (G := Multiplicative (ZMod 2 × ZMod 2)) (D := 1) 1 where
  X _ := 1
  map_mul' _ _ := by simp

private lemma isSplitIndexSymmetric_zeroSimpsTensor :
    IsSplitIndexSymmetric zeroSimpsTensor trivialZMod2SqProjRep := fun g a b ↦ by
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [zeroSimpsTensor, trivialZMod2SqProjRep, splitLegPhase, zSign, czSign]
  · simp [zeroSimpsTensor, trivialZMod2SqProjRep, h0]

private lemma mpv_zeroState_eq_simpsState_zeroSimpsTensor (N : ℕ) [NeZero N] :
    (mpv zeroState : (Fin N → Fin 2) → ℂ) = simpsState zeroSimpsTensor N := by
  funext σ; rw [mpv_zeroState_eq_prod, simpsState]
  have hprod : ∀ (k : ℕ) (f : Fin k → Matrix (Fin 1) (Fin 1) ℂ),
      (List.ofFn f).prod 0 0 = ∏ i : Fin k, f i 0 0 := by
    intro k; induction k with
    | zero => intro _; simp [List.ofFn_zero, Fin.prod_univ_zero]
    | succ k ih => intro f; simp [List.ofFn_succ, Matrix.mul_apply, ih, Fin.prod_univ_succ]
  rw [Matrix.trace_fin_one, hprod]; dsimp only
  by_cases hall : ∀ k : Fin N, σ k = 0
  · simp [zeroSimpsTensor, hall]
  · push Not at hall; obtain ⟨k, hk⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]),
      Finset.prod_eq_zero (Finset.mem_univ k)
        (by simp only [zeroSimpsTensor, hk, false_and, ↓reduceIte, Matrix.zero_apply])]

/-- **Binary phase classification of normal `ℤ₂ × ℤ₂` split-index MPS:** every normal MPS
realization `A` of a split-index symmetric tensor `S` lies in the trivial (`zeroState`) phase iff
`[ω] = 0`, in the nontrivial (`stateTensor`) phase iff `[ω] ≠ 0`, and in exactly one of the two
(`arXiv:2404.15883`, §§3.4, 6.3; `arXiv:2502.20257`, line 3970). -/
theorem simps_binary_phase_classification
    {D_S D_A : ℕ} (hDS : 0 < D_S) (hDA : 0 < D_A)
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω}
    (hS : IsSplitIndexSymmetric S ρ) {A : MPSTensor 2 D_A} (hA : Kraus.IsNormal A)
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N) :
    (IsSameCombinedSymmetryPointwiseMPSPhase A zeroState ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) = 0) ∧
    (IsSameCombinedSymmetryPointwiseMPSPhase A stateTensor ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) ≠ 0) ∧
    (IsSameCombinedSymmetryPointwiseMPSPhase A zeroState ↔
      ¬ IsSameCombinedSymmetryPointwiseMPSPhase A stateTensor) := by
  have htriv_coc := ScalarCocycle.isMulCocycle₂_of_projRep trivialZMod2SqProjRep Nat.zero_lt_one
  have htriv : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂ htriv_coc) = 0 :=
    (H2π_eq_zero_iff_isMulCoboundary₂ htriv_coc).mpr
      (MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one htriv_coc
        (by simp [ScalarCocycle.commPhase]))
  have h1 : IsSameCombinedSymmetryPointwiseMPSPhase A zeroState ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) = 0 := by
    rw [simps_isSameCombinedSymmetryPointwiseMPSPhase_iff hDS Nat.zero_lt_one hDA Nat.zero_lt_one
      hS isSplitIndexSymmetric_zeroSimpsTensor hA zeroState_isNormal hEq
      mpv_zeroState_eq_simpsState_zeroSimpsTensor, htriv]
  have h2 : IsSameCombinedSymmetryPointwiseMPSPhase A stateTensor ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) ≠ 0 := by
    rw [simps_isSameCombinedSymmetryPointwiseMPSPhase_iff hDS (by decide : 0 < 2) hDA
      (by decide : 0 < 3) hS clusterProjRep_mul_simpsTensor hA stateTensor_isNormal hEq
      (fun N _ ↦ (simpsState_simpsTensor_eq_mpv_stateTensor N).symm)]
    have hω := ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS
    have hcl := ScalarCocycle.isMulCocycle₂_of_projRep clusterProjRep (by decide : 0 < 2)
    rw [MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq hω hcl]
    have hcl_ne : ScalarCocycle.commPhase clusterOmega zmod2SqGenZ zmod2SqGenCZ ≠ 1 :=
      fun h ↦ cluster_isNontrivialSPT ((H2π_eq_zero_iff_isMulCoboundary₂ hcl).mpr
        (MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one hcl h))
    have hcl_neg : ScalarCocycle.commPhase clusterOmega zmod2SqGenZ zmod2SqGenCZ = -1 :=
      (MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one hcl).resolve_left hcl_ne
    rw [hcl_neg]
    constructor
    · intro h
      exact ScalarCocycle.H2π_ne_zero_of_commPhase_ne_one hω (zmod2Sq_mul_comm _ _)
        (by rw [h]; intro h1; exact absurd (congrArg Units.val h1) (by norm_num))
    · intro hne
      exact (MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one hω).resolve_left
        fun h1 ↦ hne ((H2π_eq_zero_iff_isMulCoboundary₂ hω).mpr
          (MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one hω h1))
  exact ⟨h1, h2, by rw [h1, h2, not_not]⟩

end ControlledZGauging
