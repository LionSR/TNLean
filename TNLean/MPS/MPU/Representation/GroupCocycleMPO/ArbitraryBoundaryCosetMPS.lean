/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import QICLean.Algebra.Cohomology.StabilizerCocycleReconstruction
import TNLean.MPS.FundamentalTheorem.OperatorGroup.PermutedBlocks
import TNLean.MPS.MPU.Representation.GroupCocycleMPO.ArbitraryBoundary
import TNLean.MPS.MPU.Representation.GroupCocycleMPO.FusionTensors
import TNLean.MPS.Tensor.Words.CyclicTraceForcedBond

/-!
# Arbitrary-boundary group-cocycle coset matrix product states and action tensors

**Source.** Garre-Rubio, Lootens, Molnár 2023 (arXiv:2203.12563), subsubsection "Arbitrary
boundary condition case", `Papers/2203.12563/REsubmission.tex` lines 2098–2201: for a finite
group `G`, a three-cocycle `ω`, a subgroup `H ≤ G` trivializing `ω`, and a compatible permutation
two-cochain `L : G × G → PermutationCochains.representation G X ℂˣ` on a `G`-set `X` (such as
`X = G ⧸ H`), the source writes MPS blocks `A_x` on `ℂ[G] ⊗ ℂ[G]` and action tensors intended
to satisfy Eq. `(MPOsymG)` under `boundaryTensor`.

**Local fix (bond dimension `|G|` per block):** `Papers/2203.12563/REsubmission.tex` lines
2100–2200 assign each block `x` virtual bond dimension `|G/H|` with virtual labels
`k • x ∈ X`. Because `boundaryTensor` couples neighboring sites by `l_i = k_{i+1}` in `G` while
the printed bond-`|G/H|` tensor couples them only by `l_i⁻¹ • x = k_{i+1}⁻¹ • x` in `G/H`, the
printed tensor fails `V W = 1`, Eq. `(MPOsymG)`, and `O_e |ψ_x⟩ = |ψ_x⟩` whenever `|H| > 1`
(proved below on `G = ℤ₂`, `X = PUnit`, `ω = 1`, `L = 0`, where every printed weight equals
`1`). Giving each block the full group bond space `ℂ[G]` (`cosetMPSTensor`) repairs every
identity for every `H ≤ G`: each block is injective, satisfies exact Eq. `(MPOsymG)`, yields
`O_g |ψ_x⟩ = |ψ_{g • x}⟩` with `O_e |ψ_x⟩ = |ψ_x⟩`, and realizes `lSymbol = -L` against the
fusion tensors of `FusionTensors.lean`. For normalized `ω`, `O_e |ψ_x^{printed}⟩ = |ψ_x⟩` for
every `H ≤ G`, and for a free action (`H = ⊥`) the two tensors are gauge-equivalent by a bond
permutation. See `docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`.

## Main definitions and results

* `boundaryFamily`, `boundaryFusionData`, `mulTensor_boundaryTensor`, `isReduction_boundaryFusion`,
  `boundaryFusionData_omega`: arbitrary-boundary fusion factorization and anomaly `ω⁻¹`.
* `cosetMPSTensor`, `cosetActionV`, `cosetActionW`, `cosetBlockActionData`,
  `isInjective_cosetMPSTensor`, `actTensor_boundaryTensor_cosetMPSTensor`,
  `carriesMPV_boundaryTensor_cosetMPSTensor`, `cosetBlockActionData_lSymbol`: bond-`|G|` coset
  MPS blocks, exact Eq. `(MPOsymG)`, periodic invariance, and exact L-symbol `-L`.
* `exists_d₂₃_eq_constCochain_quotient`, `exists_cosetMPS_of_isMulCoboundary₃_comap`:
  `G ⧸ H` specialization whose identity-coset block label has stabilizer `H`.
* `printedCosetMPSTensor`, `printedCosetActionV`, `printedCosetActionW`,
  `mpo_boundaryTensor_one_mulVec_printedCosetMPSTensor`,
  `gaugeEquiv_cosetMPSTensor_printedCosetMPSTensor`,
  `printedCosetMPSTensor_not_mpoSymG_of_zmod2`, `printedCosetMPSTensor_not_in_range_one_of_zmod2`:
  printed bond-`|G/H|` tensors, `O_e`-projection, free-action exactness, and `ℤ₂` counterexample.
-/

noncomputable section

open scoped BigOperators Matrix Kronecker ScalarCohomology
open ScalarCohomology PermutationCochains

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor.GroupCocycle

open MPOTensor.GroupFamily

section General

variable {G : Type} [Group G] {n : ℕ} (e : G ≃ Fin n)

/-! ### Arbitrary-boundary group family and fusion tensors -/

/-- The arbitrary-boundary tensors `T_g` (arXiv:2203.12563, lines 2005–2024) as a
`MPOTensor.GroupFamily` with bond dimension `|G|`. -/
def boundaryFamily (ω : G × G × G → ℂˣ) : GroupFamily G (Fin (n * n)) where
  bondDim _ := n
  bondDim_pos _ := (e 1).pos
  tensor := boundaryTensor e ω

section BoundaryFusion
variable {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω)
include hω

/-- **Exact fusion factorization for `boundaryTensor`** (`fusiontensorG`, arXiv:2203.12563,
lines 2001 and 2025–2043): `(T_g T_h)^{i,j} = F^>_{g,h} T_{gh}^{i,j} F^<_{g,h}`. -/
theorem mulTensor_boundaryTensor (g h : G) (i j : Fin (n * n)) :
    mulTensor (boundaryTensor e ω g) (boundaryTensor e ω h) (i, j) =
      fusionW e ω g h * boundaryTensor e ω (g * h) (i, j) * fusionV e ω g h := by
  ext p q; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective q; rw [mul_fusionV_apply]
  simp only [mulTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.mul_apply, fusionW, Matrix.of_apply, pairLabel,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv (siteShift e h b, siteShift e h d))
      (fun r _ hr ↦ by rw [boundaryTensor_apply e ω h, ite_eq_right fun hh ↦ hr hh.2, mul_zero])
      (by simp),
    Finset.sum_eq_single b (fun r _ hr ↦ by rw [ite_eq_right fun hh ↦ hr hh.2.symm]) (by simp)]
  simp only [and_true]
  by_cases ha : a = siteShift e h b
  · subst ha; by_cases hc : c = siteShift e h d
    · subst hc; simp only [↓reduceIte, boundaryTensor_apply, and_true]
      by_cases hj : j = finProdFinEquiv (b, d)
      · subst hj
        rw [show finProdFinEquiv (siteShift e g (siteShift e h b),
              siteShift e g (siteShift e h d)) =
            finProdFinEquiv (siteShift e (g * h) b, siteShift e (g * h) d) by
          simp [siteShift_apply, mul_assoc]]
        by_cases hi : i = finProdFinEquiv (siteShift e (g * h) b, siteShift e (g * h) d)
        · subst hi
          have key := congrArg Units.val (phase_site hω g h (e.symm d) (e.symm b))
          simp only [Units.val_mul, Units.val_inv_eq_inv_val] at key
          simp only [siteShift_apply, Equiv.symm_apply_apply, and_self, ↓reduceIte,
            Units.val_inv_eq_inv_val]
          rw [key]; ring
        · simp only [siteShift_apply] at hi; simp [hi]
      · simp [hj]
    · simp only [hc, ↓reduceIte, boundaryTensor_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      rw [ite_eq_right fun h1 ↦ hc h1.1.2.symm, zero_mul]
  · simp only [ha, ↓reduceIte, zero_mul, boundaryTensor_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, ite_self]
    rw [ite_eq_right fun h1 ↦ ha h1.1.1.symm, zero_mul]

/-- **Left fusion zipper for `boundaryTensor`** (arXiv:2203.12563, lines 2025–2043). -/
theorem fusionV_mul_mulTensor_boundary (g h : G) (i j : Fin (n * n)) :
    fusionV e ω g h * mulTensor (boundaryTensor e ω g) (boundaryTensor e ω h) (i, j) =
      boundaryTensor e ω (g * h) (i, j) * fusionV e ω g h := by
  rw [mulTensor_boundaryTensor e hω, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    fusionV_mul_fusionW, Matrix.one_mul]

/-- **Right fusion zipper for `boundaryTensor`** (arXiv:2203.12563, lines 2025–2043). -/
theorem mulTensor_boundary_mul_fusionW (g h : G) (i j : Fin (n * n)) :
    mulTensor (boundaryTensor e ω g) (boundaryTensor e ω h) (i, j) * fusionW e ω g h =
      fusionW e ω g h * boundaryTensor e ω (g * h) (i, j) := by
  rw [mulTensor_boundaryTensor e hω, Matrix.mul_assoc, fusionV_mul_fusionW, Matrix.mul_one]

/-- **Fusion reduction on `boundaryTensor`** at every word length
(arXiv:2203.12563, lines 2001 and 2025–2043). -/
theorem isReduction_boundaryFusion (g h : G) :
    MPTensor.IsReduction (mulTensor (boundaryTensor e ω g) (boundaryTensor e ω h))
      (boundaryTensor e ω (g * h)) (fusionV e ω g h) (fusionW e ω g h) := by
  refine ⟨fusionV_mul_fusionW ω g h, fun w ↦ ?_⟩
  have hw := Kraus.evalWord_intertwine (boundaryTensor e ω (g * h))
    (mulTensor (boundaryTensor e ω g) (boundaryTensor e ω h)) (fusionV e ω g h)
    (fun ij ↦ (fusionV_mul_mulTensor_boundary e hω g h ij.1 ij.2).symm) w
  rw [← hw, Matrix.mul_assoc, fusionV_mul_fusionW, Matrix.mul_one]

/-- The fusion tensors of arXiv:2203.12563, equation `ftexam`, for `boundaryFamily`. -/
def boundaryFusionData : (boundaryFamily e ω).FusionData where
  V := fusionV e ω; W := fusionW e ω; isReduction := isReduction_boundaryFusion e hω

/-- The two fusion trees of `boundaryFusionData` differ by `ω(g,h,k)⁻¹`
(arXiv:2203.12563, line 2044). -/
theorem boundaryFusionData_leftV (g h k : G) :
    (boundaryFusionData e hω).leftV g h k =
      ((ω (g, h, k))⁻¹ : ℂˣ) • (boundaryFusionData e hω).rightV g h k := by
  have hcast : ∀ {a b : G} (p : a = b) {m : ℕ}
      (M : Matrix (Fin ((boundaryFamily e ω).bondDim a)) (Fin m) ℂ),
      (boundaryFamily e ω).castMat p * M = M := fun p M ↦ by subst p; simp
  rw [FusionData.leftV, FusionData.rightV, hcast]; exact fusionV_mul_kronId hω g h k

end BoundaryFusion

/-- Every arbitrary-boundary tensor `T_g` has nonvanishing words of every length. -/
theorem exists_evalWord_boundaryTensor_ne_zero (ω : G × G × G → ℂˣ) (g : G) (N : ℕ) :
    ∃ w : List (Fin (n * n) × Fin (n * n)),
      N ≤ w.length ∧ Kraus.evalWord (boundaryTensor e ω g) w ≠ 0 := by
  let a : Fin (n * n) × Fin (n * n) :=
    (finProdFinEquiv (siteShift e g (e 1), siteShift e g (e 1)), finProdFinEquiv (e 1, e 1))
  have ha : boundaryTensor e ω g a =
      (ω (g, 1, 1) : ℂ) • Matrix.single (e 1) (e 1) (1 : ℂ) := by
    ext k l
    simp only [a, boundaryTensor_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rcases eq_or_ne (e 1) k with rfl | hk <;> rcases eq_or_ne (e 1) l with rfl | hl <;> simp_all
  have hpow : ∀ m : ℕ, Kraus.evalWord (boundaryTensor e ω g) (List.replicate (m + 1) a) =
      ((ω (g, 1, 1) : ℂ) ^ (m + 1)) • Matrix.single (e 1) (e 1) (1 : ℂ) := fun m ↦ by
    induction m with
    | zero => simp [ha]
    | succ m ih =>
      rw [List.replicate_succ, Kraus.evalWord_cons, ha, ih]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.single_mul_single_same,
        mul_one, ← pow_succ]
  refine ⟨List.replicate (N + 1) a, by simp, fun h0 ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M (e 1) (e 1)) (hpow N ▸ h0)
  simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one,
    Matrix.zero_apply] at h00
  exact pow_ne_zero (N + 1) (Units.ne_zero (ω (g, 1, 1))) h00

/-- **The arbitrary-boundary family carries `ω⁻¹`** (arXiv:2203.12563, line 2044). -/
theorem boundaryFusionData_omega {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω) :
    (boundaryFusionData e hω).omega = ω⁻¹ := by
  funext ⟨g, h, k⟩
  have hz : (boundaryFusionData e hω).IsAssociator g h k ((ω (g, h, k))⁻¹ : ℂˣ) :=
    ⟨0, fun w _ ↦ by rw [boundaryFusionData_leftV, Matrix.smul_mul, Units.smul_def]⟩
  have hdp := MPSTensor.isDressedProportional_dressedScalar ⟨_, Units.ne_zero _, hz⟩
  apply Units.ext; simp only [Pi.inv_apply]
  refine hdp.eq_of_forall_exists_ne_zero hz fun N ↦ ?_
  obtain ⟨w, hw, hne⟩ := exists_evalWord_boundaryTensor_ne_zero e ω (g * h * k) N
  exact ⟨w, hw, fun h0 ↦ hne (by
    have hred := ((boundaryFusionData e hω).isReduction_left g h k).evalWord w
    rw [h0, Matrix.zero_mul] at hred; exact hred.symm)⟩

/-! ### Group-bond coset MPS tensors and action tensors -/

section CosetMPS

variable {X : Type*} [MulAction G X]

section Explicit
variable (L : G × G → representation G X ℂˣ)

/-- **The group-bond coset MPS tensor** of bond dimension `|G|` per block `x ∈ X`: nonzero at
physical `(k, l)` and virtual `(k, l)` with value `(L^{k⁻¹ • x}_{l, l⁻¹ k})⁻¹`. Local fix of
arXiv:2203.12563, `REsubmission.tex` lines 2100–2116; see
`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`. -/
def cosetMPSTensor (x : X) : MPSTensor (n * n) n :=
  fun p ↦ Matrix.of fun k l ↦ if p = finProdFinEquiv (k, l) then
    (((twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) (e.symm l)
      ((e.symm l)⁻¹ * e.symm k))⁻¹ : ℂˣ) : ℂ) else 0

theorem cosetMPSTensor_apply (x : X) (p : Fin (n * n)) (k l : Fin n) :
    cosetMPSTensor e L x p k l = if p = finProdFinEquiv (k, l) then
      (((twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) (e.symm l)
        ((e.symm l)⁻¹ * e.symm k))⁻¹ : ℂˣ) : ℂ) else 0 := rfl

/-- At `(k⁻¹, l⁻¹)`, `cosetMPSTensor` evaluates to `(L^{k • x}_{l⁻¹, l k⁻¹})⁻¹`
(arXiv:2203.12563, `REsubmission.tex` line 2115). -/
theorem cosetMPSTensor_inv_apply (x : X) (k l : G) :
    cosetMPSTensor e L x (finProdFinEquiv (e k⁻¹, e l⁻¹)) (e k⁻¹) (e l⁻¹) =
      (((twoCochainEquiv.symm L (k • x) l⁻¹ (l * k⁻¹))⁻¹ : ℂˣ) : ℂ) := by
  simp [cosetMPSTensor_apply]

/-- Every block `cosetMPSTensor e L x` is injective. -/
theorem isInjective_cosetMPSTensor (x : X) : Kraus.IsInjective (cosetMPSTensor e L x) := by
  refine Submodule.eq_top_of_forall_single_mem _ fun k l ↦ ?_
  let u := twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) (e.symm l) ((e.symm l)⁻¹ * e.symm k)
  rw [show Matrix.single k l (1 : ℂ) =
      (u : ℂ) • cosetMPSTensor e L x (finProdFinEquiv (k, l)) by
    ext a b
    simp only [Matrix.smul_apply, cosetMPSTensor_apply, Matrix.single_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h : k = a ∧ l = b
    · rcases h with ⟨rfl, rfl⟩; simp [u]
    · simp [h]]
  exact Submodule.smul_mem _ (u : ℂ) (Submodule.subset_span ⟨finProdFinEquiv (k, l), rfl⟩)

/-- Every block `cosetMPSTensor e L x` is normal. -/
theorem isNormal_cosetMPSTensor (x : X) : Kraus.IsNormal (cosetMPSTensor e L x) :=
  (isInjective_cosetMPSTensor e L x).isNormal

/-- Periodic amplitude of `cosetMPSTensor` on a half-site configuration `i ↦ (b_i, b_{i+1})`. -/
theorem mpv_cosetMPSTensor_halfSiteConfig {N : ℕ} [NeZero N] (x : X) (b : Fin N → Fin n) :
    MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig b) =
      ∏ i : Fin N, (((twoCochainEquiv.symm L ((e.symm (b i))⁻¹ • x) (e.symm (b (i + 1)))
        ((e.symm (b (i + 1)))⁻¹ * e.symm (b i)))⁻¹ : ℂˣ) : ℂ) := by
  rw [MPSTensor.mpv_eq_prod_of_forced_bond (cosetMPSTensor e L x) (halfSiteConfig b) b]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [cosetMPSTensor_apply, halfSiteConfig]
  · intro g hg; obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    exact ⟨i, by
      simp only [cosetMPSTensor_apply, halfSiteConfig, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      exact ite_eq_right fun h ↦ hi h.1.symm⟩

/-- Every periodic amplitude of `cosetMPSTensor` vanishes outside the support of `O_e`. -/
theorem mpv_cosetMPSTensor_eq_zero_of_not_exists_halfSiteConfig {N : ℕ} [NeZero N] (x : X)
    {σ : Fin N → Fin (n * n)} (hσ : ¬ ∃ b, σ = halfSiteConfig b) :
    MPTensor.mpv (cosetMPSTensor e L x) σ = 0 := by
  rw [MPSTensor.mpv_eq_sum_cyclic]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hσ ⟨b, h⟩); simp only [halfSiteConfig] at hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cosetMPSTensor_apply, ite_eq_right hi])

/-- **The left action tensor** `V_{g,x}` for `cosetMPSTensor` (group-bond counterpart of
arXiv:2203.12563, lines 2117–2136). -/
def cosetActionV (g : G) (x : X) : Matrix (Fin n) (Fin (n * n)) ℂ :=
  Matrix.of fun a p ↦ let kl := finProdFinEquiv.symm p
    if kl.1 = kl.2 ∧ a = siteShift e g kl.1 then
      (((twoCochainEquiv.symm L ((e.symm kl.1)⁻¹ • x) g (e.symm kl.1))⁻¹ : ℂˣ) : ℂ) else 0

/-- **The right action tensor** `W_{g,x}` for `cosetMPSTensor`. -/
def cosetActionW (g : G) (x : X) : Matrix (Fin (n * n)) (Fin n) ℂ :=
  Matrix.of fun p a ↦ let kl := finProdFinEquiv.symm p
    if kl.1 = kl.2 ∧ a = siteShift e g kl.1 then
      ((twoCochainEquiv.symm L ((e.symm kl.1)⁻¹ • x) g (e.symm kl.1) : ℂˣ) : ℂ) else 0

theorem cosetActionV_apply (g : G) (x : X) (a k₁ k₂ : Fin n) :
    cosetActionV e L g x a (finProdFinEquiv (k₁, k₂)) = if k₁ = k₂ ∧ a = siteShift e g k₁ then
      (((twoCochainEquiv.symm L ((e.symm k₁)⁻¹ • x) g (e.symm k₁))⁻¹ : ℂˣ) : ℂ) else 0 := by
  simp only [cosetActionV, Matrix.of_apply, Equiv.symm_apply_apply]

theorem cosetActionW_apply (g : G) (x : X) (k₁ k₂ a : Fin n) :
    cosetActionW e L g x (finProdFinEquiv (k₁, k₂)) a = if k₁ = k₂ ∧ a = siteShift e g k₁ then
      ((twoCochainEquiv.symm L ((e.symm k₁)⁻¹ • x) g (e.symm k₁) : ℂˣ) : ℂ) else 0 := by
  simp only [cosetActionW, Matrix.of_apply, Equiv.symm_apply_apply]

private theorem cosetActionV_mul_apply {m : ℕ} (g : G) (x : X)
    (M : Matrix (Fin (n * n)) (Fin m) ℂ) (a : Fin n) (q : Fin m) :
    (cosetActionV e L g x * M) a q =
      (((twoCochainEquiv.symm L ((e.symm (siteShift e g⁻¹ a))⁻¹ • x) g
          (e.symm (siteShift e g⁻¹ a)))⁻¹ : ℂˣ) : ℂ) *
        M (finProdFinEquiv (siteShift e g⁻¹ a, siteShift e g⁻¹ a)) q := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single
    (finProdFinEquiv (siteShift e g⁻¹ a, siteShift e g⁻¹ a))]
  · simp [cosetActionV_apply, siteShift_apply]
  · intro p hp; obtain ⟨⟨k₁, k₂⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [cosetActionV_apply]; split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact absurd (by simp [siteShift_apply]) hp
    · simp

private theorem mul_cosetActionV_apply {m : ℕ} (g : G) (x : X)
    (M : Matrix (Fin m) (Fin n) ℂ) (q : Fin m) (k₁ k₂ : Fin n) :
    (M * cosetActionV e L g x) q (finProdFinEquiv (k₁, k₂)) = if k₁ = k₂ then
      M q (siteShift e g k₁) *
        (((twoCochainEquiv.symm L ((e.symm k₁)⁻¹ • x) g (e.symm k₁))⁻¹ : ℂˣ) : ℂ) else 0 := by
  rw [Matrix.mul_apply]; by_cases hk : k₁ = k₂
  · subst hk; rw [Fintype.sum_eq_single (siteShift e g k₁)]
    · simp [cosetActionV_apply]
    · intro a ha; rw [cosetActionV_apply, ite_eq_right fun h ↦ ha h.2, mul_zero]
  · simp [cosetActionV_apply, hk]

private theorem cosetActionW_mul_apply {m : ℕ} (g : G) (x : X)
    (M : Matrix (Fin n) (Fin m) ℂ) (k₁ k₂ : Fin n) (q : Fin m) :
    (cosetActionW e L g x * M) (finProdFinEquiv (k₁, k₂)) q = if k₁ = k₂ then
      ((twoCochainEquiv.symm L ((e.symm k₁)⁻¹ • x) g (e.symm k₁) : ℂˣ) : ℂ) *
        M (siteShift e g k₁) q else 0 := by
  rw [Matrix.mul_apply]; by_cases hk : k₁ = k₂
  · subst hk; rw [Fintype.sum_eq_single (siteShift e g k₁)]
    · simp [cosetActionW_apply]
    · intro a ha; rw [cosetActionW_apply, ite_eq_right fun h ↦ ha h.2, zero_mul]
  · simp [cosetActionW_apply, hk]

/-- `V_{g,x} W_{g,x} = 1` for the group-bond coset action tensors. -/
theorem cosetActionV_mul_cosetActionW (g : G) (x : X) :
    cosetActionV e L g x * cosetActionW e L g x = 1 := by
  ext a b; rw [cosetActionV_mul_apply, cosetActionW_apply, Matrix.one_apply]
  have hshift : b = siteShift e g (siteShift e g⁻¹ a) ↔ a = b := by simp [siteShift_apply, eq_comm]
  simp only [true_and, hshift]; split_ifs <;> simp

end Explicit

section Compatible
variable {ω : G × G × G → ℂˣ} {L : G × G → representation G X ℂˣ}
  (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω)
include hL

/-- **Exact Eq. `(MPOsymG)` for `boundaryTensor` and `cosetMPSTensor`**:
`(T_g · A_x)^p = W_{g,x} A_{g • x}^p V_{g,x}` (arXiv:2203.12563, lines 2138–2200, with the
bond-`|G|` local fix). -/
theorem actTensor_boundaryTensor_cosetMPSTensor (g : G) (x : X) (p : Fin (n * n)) :
    actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x) p =
      cosetActionW e L g x * cosetMPSTensor e L (g • x) p * cosetActionV e L g x := by
  ext u v; obtain ⟨⟨k₁, k₂⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [mul_cosetActionV_apply, cosetActionW_mul_apply]
  simp only [actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv (k₁, l₁))
    (fun q _ hq ↦ by rw [boundaryTensor_apply, ite_eq_right fun hh ↦ hq hh.1, zero_mul])
    (by simp)]
  by_cases hk : k₁ = k₂
  · by_cases hl : l₁ = l₂
    · subst hk hl
      simp only [↓reduceIte, boundaryTensor_apply, cosetMPSTensor_apply, true_and,
        siteShift_apply, Equiv.symm_apply_apply]
      by_cases hp : p = finProdFinEquiv (e (g * e.symm k₁), e (g * e.symm l₁))
      · subst hp
        have hcomp := congrArg Units.val ((d₂₃_eq_constCochain_iff L ω).1 hL
          ((e.symm k₁)⁻¹ • x) g (e.symm l₁) ((e.symm l₁)⁻¹ * e.symm k₁))
        simp only [Units.val_mul, mul_inv_cancel_left, smul_smul, mul_assoc,
          mul_inv_cancel, mul_one] at hcomp
        have hsmul : (g * e.symm k₁)⁻¹ • g • x = (e.symm k₁)⁻¹ • x := by rw [smul_smul]; group
        have hmul : (g * e.symm l₁)⁻¹ * (g * e.symm k₁) = (e.symm l₁)⁻¹ * e.symm k₁ := by group
        simp only [↓reduceIte, hsmul, hmul, Units.val_inv_eq_inv_val]
        field_simp [Units.ne_zero]; linear_combination -hcomp
      · simp [hp]
    · simp only [hl, ↓reduceIte, cosetMPSTensor_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq, and_false, mul_zero]
  · simp only [hk, ↓reduceIte, zero_mul, ite_self, cosetMPSTensor_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, false_and, mul_zero]

/-- **Exact left action zipper**: `V_{g,x} (T_g · A_x)^p = A_{g • x}^p V_{g,x}`. -/
theorem cosetActionV_mul_actTensor_boundaryTensor (g : G) (x : X) (p : Fin (n * n)) :
    cosetActionV e L g x * actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x) p =
      cosetMPSTensor e L (g • x) p * cosetActionV e L g x := by
  rw [actTensor_boundaryTensor_cosetMPSTensor e hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    cosetActionV_mul_cosetActionW, Matrix.one_mul]

/-- **Exact right action zipper**: `(T_g · A_x)^p W_{g,x} = W_{g,x} A_{g • x}^p`. -/
theorem actTensor_boundaryTensor_mul_cosetActionW (g : G) (x : X) (p : Fin (n * n)) :
    actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x) p * cosetActionW e L g x =
      cosetActionW e L g x * cosetMPSTensor e L (g • x) p := by
  rw [actTensor_boundaryTensor_cosetMPSTensor e hL, Matrix.mul_assoc,
    cosetActionV_mul_cosetActionW, Matrix.mul_one]

/-- **Exact action reduction**: `(V_{g,x}, W_{g,x})` reduces `T_g · A_x` onto `A_{g • x}`. -/
theorem isReduction_cosetAction (g : G) (x : X) :
    MPTensor.IsReduction (actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x))
      (cosetMPSTensor e L (g • x)) (cosetActionV e L g x) (cosetActionW e L g x) := by
  refine ⟨cosetActionV_mul_cosetActionW e L g x, fun w ↦ ?_⟩
  have hw := Kraus.evalWord_intertwine (cosetMPSTensor e L (g • x))
    (actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x)) (cosetActionV e L g x)
    (fun p ↦ (cosetActionV_mul_actTensor_boundaryTensor e hL g x p).symm) w
  rw [← hw, Matrix.mul_assoc, cosetActionV_mul_cosetActionW, Matrix.mul_one]

/-- The group-bond coset action tensors as `BlockActionData` for `boundaryFamily`. -/
def cosetBlockActionData : BlockActionData (boundaryFamily e ω) (cosetMPSTensor e L) where
  V := cosetActionV e L; W := cosetActionW e L; isReduction := isReduction_cosetAction e hL

/-- **Periodic invariance (`CarriesMPV`)**: `O_g |ψ_{A_x}⟩ = |ψ_{A_{g • x}}⟩` for `N > 0`
(arXiv:2203.12563, lines 2098 and 2138–2200). -/
theorem carriesMPV_boundaryTensor_cosetMPSTensor (g : G) (x : X) :
    CarriesMPV (boundaryTensor e ω g) (cosetMPSTensor e L x) (cosetMPSTensor e L (g • x)) := by
  intro N hN; rw [MPOTensor.mpo_mulVec_mpv]; funext σ
  obtain ⟨p, w, hw⟩ := List.exists_cons_of_ne_nil
    (show List.ofFn σ ≠ [] by simpa [List.ofFn_eq_nil_iff] using Nat.pos_iff_ne_zero.mp hN)
  have hint := Kraus.evalWord_intertwine (cosetMPSTensor e L (g • x))
    (actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x)) (cosetActionV e L g x)
    (fun q ↦ (cosetActionV_mul_actTensor_boundaryTensor e hL g x q).symm) w
  simp only [MPTensor.mpv, MPTensor.coeff, hw, Kraus.evalWord_cons]
  rw [actTensor_boundaryTensor_cosetMPSTensor e hL g x p, Matrix.mul_assoc, Matrix.mul_assoc,
    ← hint, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    cosetActionV_mul_cosetActionW, Matrix.mul_one]

private theorem cosetActionV_mul_idKron_assoc (g h : G) (x : X) :
    cosetActionV e L g (h • x) * idKron n (cosetActionV e L h x) *
        mulTensorAssocInvMatrix n n n =
      ((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) •
        (cosetActionV e L (g * h) x * kronId (fusionV e ω g h) n) := by
  rw [mulTensorAssocInvMatrix, PEquiv.mul_toMatrix_toPEquiv]; ext r p
  obtain ⟨⟨q, c⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, id, cosetActionV_mul_apply]
  simp only [idKron, kronId, mulTensorAssocEquiv, cosetActionV, fusionV, pairLabel,
    Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
    Matrix.one_apply, Equiv.symm_symm, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.prodAssoc_apply, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    siteShift_apply]
  by_cases hr : r = e (g * (h * e.symm c))
  · subst hr; have hgh : (g * h)⁻¹ * (g * (h * e.symm c)) = e.symm c := by group
    by_cases hb : b = c
    · subst hb; by_cases ha : a = e (h * e.symm b)
      · subst ha
        have hcomp := (d₂₃_eq_constCochain_iff L ω).1 hL ((e.symm b)⁻¹ • x) g h (e.symm b)
        simp only [smul_smul, mul_inv_cancel, one_smul] at hcomp
        have hsmul : (h * e.symm b)⁻¹ • h • x = (e.symm b)⁻¹ • x := by rw [smul_smul]; group
        simp only [hgh, inv_mul_cancel_left, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hsmul,
          and_self, ↓reduceIte, one_mul, mul_one, Units.smul_def, smul_eq_mul, ← Units.val_mul]
        congr 1; rw [← mul_inv, hcomp, mul_inv, mul_inv]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      · simp [inv_mul_cancel_left, ha, Ne.symm ha]
    · simp [inv_mul_cancel_left, hb, Ne.symm hb]
  · have hneq : e ((g * h)⁻¹ * e.symm r) ≠ c := fun hEq ↦ hr <| by
      simpa [mul_assoc] using congrArg (fun z ↦ e (g * h * e.symm z)) hEq
    have hneq' : e (g⁻¹ * e.symm r) ≠ e (h * e.symm c) := fun hEq ↦ hr <| by
      simpa [mul_assoc] using congrArg (fun z ↦ e (g * e.symm z)) hEq
    have hneq2 : e (h⁻¹ * g⁻¹ * e.symm r) ≠ c := by simpa [mul_inv_rev] using hneq
    by_cases hb : b = c <;> simp_all

end Compatible

/-- **Every group-bond coset state lies in the range of `O_e`**: `O_e |ψ_{A_x}⟩ = |ψ_{A_x}⟩`
for every normalized `ω` and `N > 0`. -/
theorem mpo_boundaryTensor_one_mulVec_cosetMPSTensor {ω : G × G × G → ℂˣ}
    (hn : ScalarCohomology.IsNormalized₃ ω) (L : G × G → representation G X ℂˣ) (x : X)
    (N : ℕ) [NeZero N] :
    mpo (boundaryTensor e ω 1) N *ᵥ (fun τ ↦ MPTensor.mpv (cosetMPSTensor e L x) τ) =
      fun σ ↦ MPTensor.mpv (cosetMPSTensor e L x) σ := by
  funext σ; simp only [Matrix.mulVec, dotProduct, mpo_boundaryTensor_one_apply e hn,
    ← exists_eq_halfSiteConfig_iff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [Ne.symm hτ]) (by simp)]
  by_cases h : ∃ b, σ = halfSiteConfig b
  · simp [h]
  · rw [ite_eq_right (by simp [h]), mpv_cosetMPSTensor_eq_zero_of_not_exists_halfSiteConfig e L x h]

/-- **Exact action-tree proportionality**: `actV = (L^x_{g,h})⁻¹ • fuseV`. -/
theorem cosetBlockActionData_actV {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) {L : G × G → representation G X ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω)
    (g h : G) (x : X) :
    (cosetBlockActionData e hL).actV g h x =
      ((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) •
        (cosetBlockActionData e hL).fuseV (boundaryFusionData e hω) g h x := by
  have hcast : castIndex (fun _ : X ↦ n) (mul_smul g h x) = 1 := by simp [castIndex]
  change cosetActionV e L g (h • x) * idKron n (cosetActionV e L h x) *
      mulTensorAssocInvMatrix n n n =
    ((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) •
      (castIndex (fun _ : X ↦ n) (mul_smul g h x) *
        (cosetActionV e L (g * h) x * kronId (fusionV e ω g h) n))
  rw [hcast, Matrix.one_mul]; exact cosetActionV_mul_idKron_assoc e hL g h x

/-- **The L-symbol of `cosetBlockActionData` is `-L`**, matching `boundaryFusionData_omega`. -/
theorem cosetBlockActionData_lSymbol {ω : G × G × G → ℂˣ} (hω : groupCohomology.IsMulCocycle₃ ω)
    {L : G × G → representation G X ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω) :
    (cosetBlockActionData e hL).lSymbol (boundaryFusionData e hω) = -L := by
  apply twoCochainEquiv.symm.injective; funext x g h
  let F := boundaryFamily e ω; let fd := boundaryFusionData e hω
  let ad := cosetBlockActionData e hL
  have hdp : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (cosetMPSTensor e L x))
      (ad.actV g h x) (ad.fuseV fd g h x) (((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) : ℂ) :=
    ⟨0, fun w _ ↦ by rw [cosetBlockActionData_actV e hω hL, Matrix.smul_mul, Units.smul_def]⟩
  rw [twoCochainEquiv_symm_neg]
  exact Units.ext (BlockActionData.eq_lSymbol_of_isDressedProportional (fd := fd) (ad := ad)
    (isNormal_cosetMPSTensor e L) (fun _ ↦ (e 1).pos)
    (carriesMPV_boundaryTensor_cosetMPSTensor e hL) hdp).symm

end CosetMPS

/-! ### Subgroup specialization on `G ⧸ H` -/

section SubgroupSpecialization

/-- **Existence of compatible L-symbols on `G ⧸ H`** (arXiv:2203.12563, lines 740–761 and
2098–2100). -/
theorem exists_d₂₃_eq_constCochain_quotient {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (H : Subgroup G)
    (htriv : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype)))
    (ψ : ScalarCocycle (MulAction.stabilizer G ((1 : G) : G ⧸ H)))
    (hψ : groupCohomology.IsMulCocycle₂ ψ) :
    ∃ L : G × G → representation G (G ⧸ H) ℂˣ,
      groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
        constCochain (G := G) (X := G ⧸ H) ω := by
  obtain ⟨β, hβ⟩ := exists_d₂₃_mul_eq_one_of_isMulCoboundary₃_comap htriv
  have hstab : ∀ a : MulAction.stabilizer G ((1 : G) : G ⧸ H), (a : G) ∈ H := fun a ↦
    (SetLike.ext_iff.mp (MulAction.stabilizer_quotient H) (a : G)).mp a.property
  let K : StabilizerRepresentatives G (G ⧸ H) ((1 : G) : G ⧸ H) :=
    StabilizerRepresentatives.ofPretransitive ((1 : G) : G ⧸ H)
  exact ⟨_, K.gauge_reconstructedLSymbol_d₂₃ hω β
    (fun a b c ↦ hβ ⟨a, hstab a⟩ ⟨b, hstab b⟩ ⟨c, hstab c⟩) hψ⟩

/-- Every element of `H` fixes the identity-coset block `((1 : G) : G ⧸ H)` under `O_h`. -/
theorem carriesMPV_boundaryTensor_cosetMPSTensor_quotient_one {ω : G × G × G → ℂˣ}
    {H : Subgroup G} {L : G × G → representation G (G ⧸ H) ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
      constCochain (G := G) (X := G ⧸ H) ω) {h : G} (hh : h ∈ H) :
    CarriesMPV (boundaryTensor e ω h)
      (cosetMPSTensor e L ((1 : G) : G ⧸ H)) (cosetMPSTensor e L ((1 : G) : G ⧸ H)) := by
  have hfix : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient H]; exact hh
  simpa only [hfix] using carriesMPV_boundaryTensor_cosetMPSTensor e hL h ((1 : G) : G ⧸ H)

/-- **Coset MPS family for a subgroup `H` trivializing `ω`** (arXiv:2203.12563, lines 2098–2100):
yields a compatible `L` on `G ⧸ H` with injective blocks permuted by `O_g`, `H`-invariance of the
identity-coset block (`h • 1H = 1H`), and L-symbol `-L`. Block distinctness is not claimed: when
`L` is independent of the block label (e.g. `ω = 1`, `L = 0`), distinct cosets yield the same
state, whose physical stabilizer is all of `G`. -/
theorem exists_cosetMPS_of_isMulCoboundary₃_comap {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (H : Subgroup G)
    (htriv : groupCohomology.IsMulCoboundary₃
      (ω ∘ Prod.map H.subtype (Prod.map H.subtype H.subtype))) :
    ∃ (L : G × G → representation G (G ⧸ H) ℂˣ)
      (hL : groupCohomology.d₂₃ (representation G (G ⧸ H) ℂˣ) L =
        constCochain (G := G) (X := G ⧸ H) ω),
      (∀ x, Kraus.IsInjective (cosetMPSTensor e L x)) ∧
      (∀ g x, CarriesMPV (boundaryTensor e ω g)
        (cosetMPSTensor e L x) (cosetMPSTensor e L (g • x))) ∧
      (∀ h ∈ H, CarriesMPV (boundaryTensor e ω h)
        (cosetMPSTensor e L ((1 : G) : G ⧸ H)) (cosetMPSTensor e L ((1 : G) : G ⧸ H))) ∧
      (cosetBlockActionData e hL).lSymbol (boundaryFusionData e hω) = -L := by
  obtain ⟨L, hL⟩ := exists_d₂₃_eq_constCochain_quotient hω H htriv 1
    ((ScalarCohomology.isMulCocycle₂_iff _).mpr fun _ _ _ ↦ by simp)
  exact ⟨L, hL, isInjective_cosetMPSTensor e L, carriesMPV_boundaryTensor_cosetMPSTensor e hL,
    fun _ hh ↦ carriesMPV_boundaryTensor_cosetMPSTensor_quotient_one e hL hh,
    cosetBlockActionData_lSymbol e hω hL⟩

end SubgroupSpecialization

/-! ### The printed bond-`|G/H|` tensor and projection onto `O_e` -/

section PrintedCosetMPS
variable {X : Type*} [MulAction G X] {m : ℕ} (eX : X ≃ Fin m)
section Explicit
variable (L : G × G → representation G X ℂˣ)

/-- **The printed bond-`|G/H|` MPS tensor** (arXiv:2203.12563, `REsubmission.tex` lines
2100–2116). -/
def printedCosetMPSTensor (x : X) : MPSTensor (n * n) m :=
  fun p ↦ Matrix.of fun a b ↦ let kl := finProdFinEquiv.symm p
    if a = eX ((e.symm kl.1)⁻¹ • x) ∧ b = eX ((e.symm kl.2)⁻¹ • x) then
      (((twoCochainEquiv.symm L ((e.symm kl.1)⁻¹ • x) (e.symm kl.2)
        ((e.symm kl.2)⁻¹ * e.symm kl.1))⁻¹ : ℂˣ) : ℂ) else 0

theorem printedCosetMPSTensor_apply (x : X) (k l : Fin n) (a b : Fin m) :
    printedCosetMPSTensor e eX L x (finProdFinEquiv (k, l)) a b =
      if a = eX ((e.symm k)⁻¹ • x) ∧ b = eX ((e.symm l)⁻¹ • x) then
        (((twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) (e.symm l)
          ((e.symm l)⁻¹ * e.symm k))⁻¹ : ℂˣ) : ℂ) else 0 := by
  simp only [printedCosetMPSTensor, Matrix.of_apply, Equiv.symm_apply_apply]

/-- At `(k⁻¹, l⁻¹)` and `(k • x, l • x)`, `printedCosetMPSTensor` reproduces
`(L^{k • x}_{l⁻¹, l k⁻¹})⁻¹` verbatim (arXiv:2203.12563, line 2115). -/
theorem printedCosetMPSTensor_inv_apply (x : X) (k l : G) :
    printedCosetMPSTensor e eX L x
        (finProdFinEquiv (e k⁻¹, e l⁻¹)) (eX (k • x)) (eX (l • x)) =
      (((twoCochainEquiv.symm L (k • x) l⁻¹ (l * k⁻¹))⁻¹ : ℂˣ) : ℂ) := by
  simp [printedCosetMPSTensor_apply]

/-- **The printed left action tensor** (arXiv:2203.12563, `REsubmission.tex` lines 2117–2136). -/
def printedCosetActionV (g : G) (x : X) : Matrix (Fin m) (Fin (n * m)) ℂ :=
  Matrix.of fun a p ↦ let ka := finProdFinEquiv.symm p
    if a = ka.2 ∧ a = eX ((e.symm ka.1)⁻¹ • x) then
      (((twoCochainEquiv.symm L ((e.symm ka.1)⁻¹ • x) g (e.symm ka.1))⁻¹ : ℂˣ) : ℂ) else 0

/-- **The printed right action tensor**: transpose-reciprocal partner of `printedCosetActionV`. -/
def printedCosetActionW (g : G) (x : X) : Matrix (Fin (n * m)) (Fin m) ℂ :=
  Matrix.of fun p a ↦ let ka := finProdFinEquiv.symm p
    if a = ka.2 ∧ a = eX ((e.symm ka.1)⁻¹ • x) then
      ((twoCochainEquiv.symm L ((e.symm ka.1)⁻¹ • x) g (e.symm ka.1) : ℂˣ) : ℂ) else 0

theorem printedCosetActionV_apply (g : G) (x : X) (a : Fin m) (k : Fin n) (a' : Fin m) :
    printedCosetActionV e eX L g x a (finProdFinEquiv (k, a')) =
      if a = a' ∧ a = eX ((e.symm k)⁻¹ • x) then
        (((twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) g (e.symm k))⁻¹ : ℂˣ) : ℂ) else 0 := by
  simp only [printedCosetActionV, Matrix.of_apply, Equiv.symm_apply_apply]

theorem printedCosetActionW_apply (g : G) (x : X) (k : Fin n) (a' a : Fin m) :
    printedCosetActionW e eX L g x (finProdFinEquiv (k, a')) a =
      if a = a' ∧ a = eX ((e.symm k)⁻¹ • x) then
        ((twoCochainEquiv.symm L ((e.symm k)⁻¹ • x) g (e.symm k) : ℂˣ) : ℂ) else 0 := by
  simp only [printedCosetActionW, Matrix.of_apply, Equiv.symm_apply_apply]

/-- On every half-site configuration, `printedCosetMPSTensor` and `cosetMPSTensor` agree. -/
theorem mpv_printedCosetMPSTensor_halfSiteConfig {N : ℕ} [NeZero N] (x : X) (b : Fin N → Fin n) :
    MPTensor.mpv (printedCosetMPSTensor e eX L x) (halfSiteConfig b) =
      MPTensor.mpv (cosetMPSTensor e L x) (halfSiteConfig b) := by
  rw [mpv_cosetMPSTensor_halfSiteConfig, MPSTensor.mpv_eq_prod_of_forced_bond
    (printedCosetMPSTensor e eX L x) (halfSiteConfig b) (fun i ↦ eX ((e.symm (b i))⁻¹ • x))]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [halfSiteConfig, printedCosetMPSTensor_apply]
  · intro c hc; obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, by rw [halfSiteConfig, printedCosetMPSTensor_apply]; exact ite_eq_right (hi ·.1)⟩

end Explicit

/-- **Projection onto the range of `O_e`**: `O_e |ψ_x^{printed}⟩ = |ψ_x⟩` for every normalized
`ω`, every `G`-set `X`, and every `N > 0`. -/
theorem mpo_boundaryTensor_one_mulVec_printedCosetMPSTensor {ω : G × G × G → ℂˣ}
    (hn : ScalarCohomology.IsNormalized₃ ω) (L : G × G → representation G X ℂˣ) (x : X)
    (N : ℕ) [NeZero N] :
    mpo (boundaryTensor e ω 1) N *ᵥ
        (fun τ ↦ MPTensor.mpv (printedCosetMPSTensor e eX L x) τ) =
      fun σ ↦ MPTensor.mpv (cosetMPSTensor e L x) σ := by
  funext σ; simp only [Matrix.mulVec, dotProduct, mpo_boundaryTensor_one_apply e hn,
    ← exists_eq_halfSiteConfig_iff, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [Ne.symm hτ]) (by simp)]
  by_cases h : ∃ b, σ = halfSiteConfig b
  · rcases h with ⟨b, rfl⟩
    rw [ite_eq_left ⟨rfl, ⟨b, rfl⟩⟩, mpv_printedCosetMPSTensor_halfSiteConfig]
  · rw [ite_eq_right (by simp [h]), mpv_cosetMPSTensor_eq_zero_of_not_exists_halfSiteConfig e L x h]

/-- **Action of `O_g` on the printed state**: `O_g |ψ_x^{printed}⟩ = |ψ_{g • x}⟩` for every
normalized three-cocycle `ω`, compatible `L`, and `N > 0`. -/
theorem mpo_boundaryTensor_mulVec_printedCosetMPSTensor {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) (hn : ScalarCohomology.IsNormalized₃ ω)
    {L : G × G → representation G X ℂˣ}
    (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω)
    (g : G) (x : X) (N : ℕ) [NeZero N] :
    mpo (boundaryTensor e ω g) N *ᵥ
        (fun τ ↦ MPTensor.mpv (printedCosetMPSTensor e eX L x) τ) =
      fun σ ↦ MPTensor.mpv (cosetMPSTensor e L (g • x)) σ := by
  rw [show mpo (boundaryTensor e ω g) N =
      mpo (boundaryTensor e ω g) N * mpo (boundaryTensor e ω 1) N by
      rw [mpo_boundaryTensor_mul e hω, mul_one],
    ← Matrix.mulVec_mulVec, mpo_boundaryTensor_one_mulVec_printedCosetMPSTensor e eX hn L x N]
  exact carriesMPV_boundaryTensor_cosetMPSTensor e hL g x N (NeZero.pos N)

end PrintedCosetMPS

/-! ### Free-action exactness (`H = ⊥`) -/

section FreeAction
variable {X : Type*} [MulAction G X] (eX : X ≃ Fin n)

/-- For a free action on a set of size `|G|`, the bond permutation
`k ↦ eX ((e.symm k)⁻¹ • x)`. -/
def freeActionBondEquiv (x : X) (hfree : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k : Fin n ↦ eX ((e.symm k)⁻¹ • x)) <|
    Finite.injective_iff_bijective.mp fun _ _ h ↦ e.symm.injective (hfree (eX.injective h))

private theorem freeActionBondEquiv_siteShift (g : G) (x : X)
    (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y)) (k : Fin n) :
    freeActionBondEquiv e eX (g • x) (hfree (g • x)) (siteShift e g k) =
      freeActionBondEquiv e eX x (hfree x) k := by
  change eX ((e.symm (siteShift e g k))⁻¹ • g • x) = eX ((e.symm k)⁻¹ • x)
  simp only [siteShift_apply, Equiv.symm_apply_apply]; congr 1; rw [smul_smul]; group

private abbrev freeBondMatrix (x : X) (hfree : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    Matrix (Fin n) (Fin n) ℂ := (freeActionBondEquiv e eX x hfree).symm.toPEquiv.toMatrix

private abbrev freeBondMatrixInv (x : X) (hfree : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    Matrix (Fin n) (Fin n) ℂ := (freeActionBondEquiv e eX x hfree).toPEquiv.toMatrix

private theorem freeBondMatrix_mul_inv (x : X) (h : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    freeBondMatrix e eX x h * freeBondMatrixInv e eX x h = 1 := by
  rw [PEquiv.toMatrix_toPEquiv_mul]; ext a b; simp [PEquiv.toMatrix_apply, Matrix.one_apply]

private theorem freeBondMatrixInv_mul (x : X) (h : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    freeBondMatrixInv e eX x h * freeBondMatrix e eX x h = 1 := by
  rw [PEquiv.toMatrix_toPEquiv_mul]; ext a b; simp [PEquiv.toMatrix_apply, Matrix.one_apply]

section Explicit
variable (L : G × G → representation G X ℂˣ)

/-- For a free action (`H = ⊥`), `printedCosetMPSTensor` is conjugate to `cosetMPSTensor`. -/
theorem printedCosetMPSTensor_eq_conj_cosetMPSTensor (x : X)
    (hfree : Function.Injective (fun k : G ↦ k⁻¹ • x)) (p : Fin (n * n)) :
    printedCosetMPSTensor e eX L x p =
      (freeActionBondEquiv e eX x hfree).symm.toPEquiv.toMatrix *
        cosetMPSTensor e L x p *
        (freeActionBondEquiv e eX x hfree).toPEquiv.toMatrix := by
  obtain ⟨⟨k, l⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; ext a b
  simp only [Matrix.submatrix_apply, id, printedCosetMPSTensor_apply, cosetMPSTensor_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have ha : k = (freeActionBondEquiv e eX x hfree).symm a ↔ a = eX ((e.symm k)⁻¹ • x) := by
    rw [eq_comm, Equiv.symm_apply_eq]; rfl
  have hb : l = (freeActionBondEquiv e eX x hfree).symm b ↔ b = eX ((e.symm l)⁻¹ • x) := by
    rw [eq_comm, Equiv.symm_apply_eq]; rfl
  by_cases h : a = eX ((e.symm k)⁻¹ • x) ∧ b = eX ((e.symm l)⁻¹ • x)
  · rcases h with ⟨h1, h2⟩
    rw [(ha.mpr h1).symm, (hb.mpr h2).symm, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right h, ite_eq_right fun ⟨h1, h2⟩ ↦ h ⟨ha.mp h1, hb.mp h2⟩]

/-- **Gauge equivalence for free actions (`H = ⊥`)**: `cosetMPSTensor` and `printedCosetMPSTensor`
are gauge-equivalent via `freeActionBondEquiv`. -/
theorem gaugeEquiv_cosetMPSTensor_printedCosetMPSTensor (x : X)
    (hfree : Function.Injective (fun k : G ↦ k⁻¹ • x)) :
    MPTensor.GaugeEquiv (cosetMPSTensor e L x) (printedCosetMPSTensor e eX L x) :=
  ⟨Units.mk (freeBondMatrix e eX x hfree) (freeBondMatrixInv e eX x hfree)
      (freeBondMatrix_mul_inv e eX x hfree) (freeBondMatrixInv_mul e eX x hfree),
    fun p ↦ printedCosetMPSTensor_eq_conj_cosetMPSTensor e eX L x hfree p⟩

private theorem printedCosetActionV_eq_conj_cosetActionV (g : G) (x : X)
    (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y)) :
    printedCosetActionV e eX L g x =
      freeBondMatrix e eX (g • x) (hfree (g • x)) * cosetActionV e L g x *
        idKron n (freeBondMatrixInv e eX x (hfree x)) := by
  ext a p; obtain ⟨⟨k, a'⟩, rfl⟩ := finProdFinEquiv.surjective p; rw [PEquiv.toMatrix_toPEquiv_mul]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, idKron, Matrix.kroneckerMap_apply,
    Equiv.symm_apply_apply, Matrix.one_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  rw [Fintype.sum_eq_single (finProdFinEquiv (k, (freeActionBondEquiv e eX x (hfree x)).symm a'))]
  · simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, cosetActionV_apply,
      printedCosetActionV_apply, ↓reduceIte, mul_one]
    have hk : k = (freeActionBondEquiv e eX x (hfree x)).symm a' ↔
        a' = eX ((e.symm k)⁻¹ • x) := by rw [eq_comm, Equiv.symm_apply_eq]; rfl
    have ha : (freeActionBondEquiv e eX (g • x) (hfree (g • x))).symm a = siteShift e g k ↔
        a = eX ((e.symm k)⁻¹ • x) := by
      rw [Equiv.symm_apply_eq, freeActionBondEquiv_siteShift e eX g x hfree k]; rfl
    by_cases h1 : a' = eX ((e.symm k)⁻¹ • x)
    · by_cases h2 : a = a'
      · subst h2; rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left ⟨hk.mpr h1, ha.mpr h1⟩]
      · rw [ite_eq_right (fun hh : a = a' ∧ _ ↦ h2 hh.1),
          ite_eq_right fun hh : _ ∧ _ = siteShift e g k ↦ h2 ((ha.mp hh.2).trans h1.symm)]
    · rw [ite_eq_right fun hh : a = a' ∧ _ ↦ h1 (hh.1 ▸ hh.2),
        ite_eq_right fun hh : k = _ ∧ _ ↦ h1 (hk.mp hh.1)]
  · intro q hq; obtain ⟨⟨k', b'⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Equiv.symm_apply_apply]
    by_cases hk : k' = k
    · subst hk
      have hb : freeActionBondEquiv e eX x (hfree x) b' ≠ a' := fun h ↦
        hq <| congrArg (fun z ↦ finProdFinEquiv (k', z)) <| (Equiv.eq_symm_apply _).2 h
      simp [hb]
    · simp [hk]

private theorem printedCosetActionW_eq_conj_cosetActionW (g : G) (x : X)
    (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y)) :
    printedCosetActionW e eX L g x =
      idKron n (freeBondMatrix e eX x (hfree x)) * cosetActionW e L g x *
        freeBondMatrixInv e eX (g • x) (hfree (g • x)) := by
  have hPW : printedCosetActionW e eX L g x = (printedCosetActionV e eX (-L) g x)ᵀ := by
    ext p a; obtain ⟨⟨k, a'⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [Matrix.transpose_apply, printedCosetActionW_apply, printedCosetActionV_apply,
      twoCochainEquiv_symm_neg, inv_inv]
  have hCW : cosetActionW e L g x = (cosetActionV e (-L) g x)ᵀ := by
    ext p a; obtain ⟨⟨k, k'⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [Matrix.transpose_apply, cosetActionW_apply, cosetActionV_apply,
      twoCochainEquiv_symm_neg, inv_inv]
  have hT : ∀ y hy, (freeBondMatrix e eX y hy)ᵀ = freeBondMatrixInv e eX y hy := fun y hy ↦ by
    ext a b; simp [PEquiv.toMatrix_apply, Equiv.eq_symm_apply, eq_comm]
  have hT' : ∀ y hy, (freeBondMatrixInv e eX y hy)ᵀ = freeBondMatrix e eX y hy :=
    fun y hy ↦ by rw [← hT y hy, Matrix.transpose_transpose]
  have hidT : ∀ M : Matrix (Fin n) (Fin n) ℂ, (idKron n M)ᵀ = idKron n Mᵀ := fun M ↦ by
    ext p q; obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp [idKron, Matrix.one_apply, eq_comm]
  rw [hPW, printedCosetActionV_eq_conj_cosetActionV e eX (-L) g x hfree,
    Matrix.transpose_mul, Matrix.transpose_mul, hidT, hT, hT', ← hCW, Matrix.mul_assoc]

/-- For a free action (`H = ⊥`), `V_{g,x} W_{g,x} = 1` for the printed action tensors. -/
theorem printedCosetActionV_mul_printedCosetActionW_of_free (g : G) (x : X)
    (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y)) :
    printedCosetActionV e eX L g x * printedCosetActionW e eX L g x = 1 := by
  rw [printedCosetActionV_eq_conj_cosetActionV e eX L g x hfree,
    printedCosetActionW_eq_conj_cosetActionW e eX L g x hfree]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (idKron n _), idKron_mul, freeBondMatrixInv_mul, idKron_one,
    Matrix.one_mul, ← Matrix.mul_assoc (cosetActionV _ _ _ _), cosetActionV_mul_cosetActionW,
    Matrix.one_mul, freeBondMatrix_mul_inv]

end Explicit

section Compatible
variable {ω : G × G × G → ℂˣ} {L : G × G → representation G X ℂˣ}
  (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y))
  (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω)
include hfree hL

/-- **Exact Eq. `(MPOsymG)` for `printedCosetMPSTensor` when `H = ⊥`**. -/
theorem actTensor_boundaryTensor_printedCosetMPSTensor_of_free (g : G) (x : X) (p : Fin (n * n)) :
    actTensor (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x) p =
      printedCosetActionW e eX L g x * printedCosetMPSTensor e eX L (g • x) p *
        printedCosetActionV e eX L g x := by
  have hact : actTensor (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x) p =
      idKron n (freeBondMatrix e eX x (hfree x)) *
        actTensor (boundaryTensor e ω g) (cosetMPSTensor e L x) p *
        idKron n (freeBondMatrixInv e eX x (hfree x)) := by
    simp only [actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
    congr 1; exact Finset.sum_congr rfl fun q _ ↦ by
      rw [printedCosetMPSTensor_eq_conj_cosetMPSTensor e eX L x (hfree x) q]
  rw [hact, actTensor_boundaryTensor_cosetMPSTensor e hL g x p,
    printedCosetActionW_eq_conj_cosetActionW e eX L g x hfree,
    printedCosetActionV_eq_conj_cosetActionV e eX L g x hfree,
    printedCosetMPSTensor_eq_conj_cosetMPSTensor e eX L (g • x) (hfree (g • x)) p]
  have h1 := freeBondMatrixInv_mul e eX (g • x) (hfree (g • x))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (freeBondMatrixInv e eX (g • x) _), h1, Matrix.one_mul,
    ← Matrix.mul_assoc (freeBondMatrixInv e eX (g • x) _), h1, Matrix.one_mul]

/-- Action reduction for `printedCosetMPSTensor` when `H = ⊥`. -/
theorem isReduction_printedCosetAction_of_free (g : G) (x : X) :
    MPTensor.IsReduction (actTensor (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x))
      (printedCosetMPSTensor e eX L (g • x))
      (printedCosetActionV e eX L g x) (printedCosetActionW e eX L g x) := by
  have hVW := printedCosetActionV_mul_printedCosetActionW_of_free e eX L g x hfree
  refine ⟨hVW, fun w ↦ ?_⟩
  have hzip : ∀ p, printedCosetActionV e eX L g x *
      actTensor (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x) p =
      printedCosetMPSTensor e eX L (g • x) p * printedCosetActionV e eX L g x := fun p ↦ by
    rw [actTensor_boundaryTensor_printedCosetMPSTensor_of_free e eX hfree hL,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW, Matrix.one_mul]
  have hw := Kraus.evalWord_intertwine (printedCosetMPSTensor e eX L (g • x))
    (actTensor (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x))
    (printedCosetActionV e eX L g x) (fun p ↦ (hzip p).symm) w
  rw [← hw, Matrix.mul_assoc, hVW, Matrix.mul_one]

/-- `BlockActionData` for `printedCosetMPSTensor` when `H = ⊥`. -/
def freePrintedCosetBlockActionData :
    BlockActionData (boundaryFamily e ω) (printedCosetMPSTensor e eX L) where
  V := printedCosetActionV e eX L; W := printedCosetActionW e eX L
  isReduction := isReduction_printedCosetAction_of_free e eX hfree hL

/-- Periodic invariance `O_g |ψ_x^{printed}⟩ = |ψ_{g • x}^{printed}⟩` when `H = ⊥`. -/
theorem carriesMPV_boundaryTensor_printedCosetMPSTensor_of_free (g : G) (x : X) :
    CarriesMPV (boundaryTensor e ω g) (printedCosetMPSTensor e eX L x)
      (printedCosetMPSTensor e eX L (g • x)) := by
  intro N hN
  have hsame : ∀ y, (fun τ : Fin N → Fin (n * n) ↦
        MPTensor.mpv (printedCosetMPSTensor e eX L y) τ) =
      fun τ ↦ MPTensor.mpv (cosetMPSTensor e L y) τ := fun y ↦ funext fun τ ↦
    ((gaugeEquiv_cosetMPSTensor_printedCosetMPSTensor e eX L y (hfree y)).sameMPV N τ).symm
  rw [hsame x, hsame (g • x)]; exact carriesMPV_boundaryTensor_cosetMPSTensor e hL g x N hN

end Compatible

/-- For a free action (`H = ⊥`), the L-symbol of `freePrintedCosetBlockActionData` is `-L`. -/
theorem freePrintedCosetBlockActionData_lSymbol {ω : G × G × G → ℂˣ}
    (hω : groupCohomology.IsMulCocycle₃ ω) {L : G × G → representation G X ℂˣ}
    (hfree : ∀ y : X, Function.Injective (fun k : G ↦ k⁻¹ • y))
    (hL : groupCohomology.d₂₃ (representation G X ℂˣ) L = constCochain (G := G) (X := X) ω) :
    (freePrintedCosetBlockActionData e eX hfree hL).lSymbol (boundaryFusionData e hω) = -L := by
  let F := boundaryFamily e ω; let fd := boundaryFusionData e hω
  let ad := freePrintedCosetBlockActionData e eX hfree hL
  have htree : ∀ g h x, ad.actV g h x =
      ((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) • ad.fuseV fd g h x := fun g h x ↦ by
    have hcast : castIndex (fun _ : X ↦ n) (mul_smul g h x) = 1 := by simp [castIndex]
    have hP : ∀ {y₁ y₂ : X}, y₁ = y₂ →
        freeBondMatrix e eX y₁ (hfree y₁) = freeBondMatrix e eX y₂ (hfree y₂) :=
      fun hy ↦ by subst hy; rfl
    change printedCosetActionV e eX L g (h • x) * idKron n (printedCosetActionV e eX L h x) *
        mulTensorAssocInvMatrix n n n =
      ((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) •
        (castIndex (fun _ : X ↦ n) (mul_smul g h x) *
          (printedCosetActionV e eX L (g * h) x * kronId (fusionV e ω g h) n))
    rw [hcast, Matrix.one_mul, printedCosetActionV_eq_conj_cosetActionV e eX L g (h • x) hfree,
      printedCosetActionV_eq_conj_cosetActionV e eX L h x hfree,
      printedCosetActionV_eq_conj_cosetActionV e eX L (g * h) x hfree, hP (mul_smul g h x)]
    let Pg := freeBondMatrix e eX (g • h • x) (hfree _)
    let Ph := freeBondMatrix e eX (h • x) (hfree _)
    let Qh := freeBondMatrixInv e eX (h • x) (hfree _)
    let Qx := freeBondMatrixInv e eX x (hfree x)
    have hlhs : Pg * cosetActionV e L g (h • x) * idKron n Qh *
          idKron n (Ph * cosetActionV e L h x * idKron n Qx) * mulTensorAssocInvMatrix n n n =
        Pg * (cosetActionV e L g (h • x) * idKron n (cosetActionV e L h x) *
            mulTensorAssocInvMatrix n n n) * idKron (n * n) Qx := by
      simp only [← idKron_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (idKron n Qh), idKron_mul, freeBondMatrixInv_mul, idKron_one,
        Matrix.one_mul, ← assocInv_mul_idKron]
    have hrhs : Pg * cosetActionV e L (g * h) x * idKron n Qx * kronId (fusionV e ω g h) n =
        Pg * (cosetActionV e L (g * h) x * kronId (fusionV e ω g h) n) * idKron (n * n) Qx := by
      rw [Matrix.mul_assoc (Pg * cosetActionV _ _ _ _), ← kronId_mul_idKron]
      simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs, cosetActionV_mul_idKron_assoc e hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  apply twoCochainEquiv.symm.injective; funext x g h
  have hdp : MPTensor.IsDressedProportional
      (actTensor (mulTensor (F.tensor g) (F.tensor h)) (printedCosetMPSTensor e eX L x))
      (ad.actV g h x) (ad.fuseV fd g h x) (((twoCochainEquiv.symm L x g h)⁻¹ : ℂˣ) : ℂ) :=
    ⟨0, fun w _ ↦ by rw [htree, Matrix.smul_mul, Units.smul_def]⟩
  rw [twoCochainEquiv_symm_neg]
  exact Units.ext (BlockActionData.eq_lSymbol_of_isDressedProportional (fd := fd) (ad := ad)
    (fun y ↦ MPTensor.isNormal_of_gaugeEquiv (isNormal_cosetMPSTensor e L y)
      (gaugeEquiv_cosetMPSTensor_printedCosetMPSTensor e eX L y (hfree y)))
    (fun _ ↦ (e 1).pos)
    (carriesMPV_boundaryTensor_printedCosetMPSTensor_of_free e eX hfree hL) hdp).symm

end FreeAction
end General

/-! ### Explicit `|H| > 1` counterexample to the printed bond-`|G/H|` construction -/

section Counterexample
local notation "G₂" => Multiplicative (ZMod 2)
local notation "L₀" => (0 : G₂ × G₂ → representation G₂ PUnit ℂˣ)
variable (e₂ : G₂ ≃ Fin 2) (e₁ : PUnit ≃ Fin 1)

/-- **Counterexample to `V W = 1` for `|H| > 1`**: for `G = ℤ₂`, `X = PUnit` (`H = G`),
`ω = 1`, `L = 0`, `printedCosetActionV * printedCosetActionW` has entry `2 ≠ 1`
(`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`). -/
theorem printedCosetActionV_mul_printedCosetActionW_ne_one_of_zmod2 :
    printedCosetActionV e₂ e₁ L₀ 1 PUnit.unit * printedCosetActionW e₂ e₁ L₀ 1 PUnit.unit ≠ 1 := by
  intro h; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h
  have h1 : ∀ u : PUnit, e₁ u = 0 := fun _ ↦ Subsingleton.elim _ _
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00
  rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl] at h00
  simp only [printedCosetActionV_apply, printedCosetActionW_apply, twoCochainEquiv_symm_zero,
    inv_one, Units.val_one, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, h1,
    and_self, ↓reduceIte, mul_one] at h00
  norm_num at h00

/-- **Counterexample to Eq. `(MPOsymG)` for `|H| > 1`**: for `G = ℤ₂`, `X = PUnit` (`H = G`),
`ω = 1`, `L = 0`, Eq. `(MPOsymG)` fails at `g = 1`, `p = (0, 0)`, bond `((1, 0), (0, 0))`
(`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`). -/
theorem printedCosetMPSTensor_not_mpoSymG_of_zmod2 :
    ∃ p : Fin (2 * 2),
      actTensor (boundaryTensor e₂ (1 : G₂ × G₂ × G₂ → ℂˣ) 1)
          (printedCosetMPSTensor e₂ e₁ L₀ PUnit.unit) p ≠
        printedCosetActionW e₂ e₁ L₀ 1 PUnit.unit *
          printedCosetMPSTensor e₂ e₁ L₀ (1 • PUnit.unit) p *
          printedCosetActionV e₂ e₁ L₀ 1 PUnit.unit := by
  refine ⟨finProdFinEquiv (0, 0), fun heq ↦ ?_⟩
  have h1 : ∀ u : PUnit, e₁ u = 0 := fun _ ↦ Subsingleton.elim _ _
  have hentry := congrArg (fun M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ ↦
    M (finProdFinEquiv (1, 0)) (finProdFinEquiv (0, 0))) heq
  have hlhs : actTensor (boundaryTensor e₂ 1 1)
      (printedCosetMPSTensor e₂ e₁ L₀ PUnit.unit) (finProdFinEquiv (0, 0))
      (finProdFinEquiv (1, 0)) (finProdFinEquiv (0, 0)) = 0 := by
    simp only [actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, boundaryTensor_apply, siteShift_apply, one_mul,
      Equiv.apply_symm_apply]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have hrhs : (printedCosetActionW e₂ e₁ L₀ 1 PUnit.unit *
      printedCosetMPSTensor e₂ e₁ L₀ (1 • PUnit.unit) (finProdFinEquiv (0, 0)) *
      printedCosetActionV e₂ e₁ L₀ 1 PUnit.unit)
      (finProdFinEquiv (1, 0)) (finProdFinEquiv (0, 0)) = 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, printedCosetActionW_apply,
      printedCosetMPSTensor_apply, printedCosetActionV_apply, twoCochainEquiv_symm_zero, inv_one,
      Units.val_one, h1, and_self, ↓reduceIte, mul_one]
  rw [hlhs, hrhs] at hentry; exact zero_ne_one hentry

/-- **Counterexample to `O_e |ψ⟩ = |ψ⟩` for `|H| > 1`**: for `G = ℤ₂`, `X = PUnit` (`H = G`),
`ω = 1`, `L = 0`, `O_e |ψ⟩ ≠ |ψ⟩` at every positive chain length `N > 0`
(`docs/paper-gaps/glm23_arbitrary_boundary_coset_mps_bond_dim.tex`). -/
theorem printedCosetMPSTensor_not_in_range_one_of_zmod2 (N : ℕ) [NeZero N] :
    mpo (boundaryTensor e₂ (1 : G₂ × G₂ × G₂ → ℂˣ) 1) N *ᵥ
        (fun τ ↦ MPTensor.mpv (printedCosetMPSTensor e₂ e₁ L₀ PUnit.unit) τ) ≠
      fun σ ↦ MPTensor.mpv (printedCosetMPSTensor e₂ e₁ L₀ PUnit.unit) σ := by
  intro heq; have h1 : ∀ u : PUnit, e₁ u = 0 := fun _ ↦ Subsingleton.elim _ _
  let σ : Fin N → Fin (2 * 2) :=
    fun i ↦ if i = 0 then finProdFinEquiv (1, 0) else finProdFinEquiv (0, 0)
  have hσ := congrFun heq σ
  have hnot : ¬ ∃ b, σ = halfSiteConfig b := by
    rw [exists_eq_halfSiteConfig_iff]; intro hall
    have hbad := hall (-1); simp only [neg_add_cancel, σ] at hbad
    by_cases hneg : (-1 : Fin N) = 0 <;> simp [hneg] at hbad
  rw [mpo_boundaryTensor_one_mulVec_printedCosetMPSTensor e₂ e₁
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩] at hσ
  dsimp only at hσ
  rw [mpv_cosetMPSTensor_eq_zero_of_not_exists_halfSiteConfig e₂ L₀ PUnit.unit hnot] at hσ
  have hrhs : MPTensor.mpv (printedCosetMPSTensor e₂ e₁ L₀ PUnit.unit) σ = 1 := by
    rw [MPSTensor.mpv_apply_of_bondOne]; refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp only [σ, hi, ↓reduceIte, printedCosetMPSTensor_apply, h1,
      twoCochainEquiv_symm_zero, inv_one, Units.val_one, and_self]
  rw [hrhs] at hσ; exact zero_ne_one hσ

end Counterexample

end MPOTensor.GroupCocycle
