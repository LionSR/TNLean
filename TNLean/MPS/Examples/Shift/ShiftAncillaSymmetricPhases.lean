/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Shift.SwapSymmetryStabilization
import TNLean.MPS.Examples.Shift.ShiftConjugationPhases
import TNLean.MPS.Examples.Shift.ShiftTildeSymmetricPhases
import TNLean.MPS.MPU.CanonicalForm.CanonicalFormAncillaBlocking
import TNLean.MPS.MPU.Symmetry.Phases.LevelTriangularReduction
import TNLean.MPS.MPU.Symmetry.Phases.SymmetryPathCriterion
import Mathlib.Combinatorics.SimpleGraph.Basic
import TNLean.MPS.Examples.Shift.ShiftStrictEquivalence
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Time-reversal and transposition ancilla equivalence of `U1Tilde` and `U2Tilde`

Proposition `prop:U1-U2-equiv-ancillatrick` of arXiv:1703.09188 (lines 2210--2235) states that,
after adjoining one $d$-dimensional identity ancilla per site, the swap-transformed shift MPUs
$\widetilde U_1^{(N)} = \mathbb S^{\otimes N}$ and
$\widetilde U_2^{(N)} = \mathbb S^{\otimes N}(T^{(N)\dagger}\otimes T^{(N)})$ are strictly
equivalent under both time reversal and transposition.

The proof conjugates $\widetilde U_1^{(N)}\otimes I_d^{\otimes N}$ by a continuous unitary path
$U(x) = (P_{2a}(x)P_{12}(x))^{\otimes N} L_{1a}(x)$ built from three layers of the continuous
symmetric unitary swap path $\mathbb S(x)$: on-site gates on $(s_2,a)$ and $(s_1,s_2)$ and a
nearest-neighbor crossed layer acting on the ancilla of site $n$ and the first physical spin of
site $n+1$. Conjugation by $U(x)$ on the left and $U(x)^\dagger$ (for time reversal) or
$U(x)^{\mathsf T}$ (for transposition) on the right is realized directly as a continuous path of
MPO tensors of bond dimension $d^4$, invariant under adjunction or transposition on every ring of
positive length. At $x = 0$ and $x = 1$, the two endpoints coincide identically for both
symmetries and reduce to the bond-padded tensors $\widetilde{\mathcal U}_1 \otimes I_d$ and
$\widetilde{\mathcal U}_2 \otimes I_d$ through virtual gauges and level-triangular reductions
preserving every positive-length periodic operator.

**Local fix (crossed-swap orientation):** Figure `fig:TR-ancilla` of arXiv:1703.09188 prints the
crossed swap between species $1$ at site $n$ and the ancilla at site $n+1$, which lands on
$\widetilde U_3 \otimes I_d$ rather than $\widetilde U_2 \otimes I_d$ on nondegenerate rings.
Following the resolved correction in `docs/paper-gaps/mpu_ancilla_three_swap_orientation.tex`,
we use the reversed crossed swap between the ancilla at site $n$ and species $1$ at site $n+1$,
landing directly on $\widetilde U_2 \otimes I_d$.

## Main definitions and results

* `MPOTensor.ancillaCrossLayer`: the nearest-neighbor crossed two-spin gate layer acting on the
  ancilla of site $n$ and the first spin of site $n+1$.
* `MPOTensor.ancillaCrossSandwich`: the bond-dimension-$d^4$ MPO tensor realizing
  $L_{1a}(G)(\mathbb S^{1,2}\otimes I_d)^{\otimes N}L_{1a}(H)$.
* `MPOTensor.mpo_ancillaCrossSandwich`: exact finite-chain operator formula for
  `ancillaCrossSandwich`.
* `MPOTensor.shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_dagger`,
  `MPOTensor.shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_transpose`:
  Proposition `prop:U1-U2-equiv-ancillatrick` for time reversal and transposition.
* `MPOTensor.shiftExampleU₁_exists_ancillaSwapDagger_equiv`,
  `MPOTensor.shiftExampleU₁_exists_ancillaSwapTranspose_equiv`: the corresponding stabilized
  swap-combined equivalences for `U₁` and `U₂`.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators
open Matrix

namespace MPOTensor

/-! ### Collapsing a diagonal-support rank-one bond factor -/

section DiagRankOneCollapse

variable {q D₀ E D : ℕ}

private theorem sum_eq_pair_of_ne [NeZero D₀] {b : Fin D₀} (hb : b ≠ 0) (f : Fin D₀ → ℂ)
    (hf : ∀ c : Fin D₀, c ≠ 0 → c ≠ b → f c = 0) :
    ∑ c : Fin D₀, f c = f 0 + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({0, b} : Finset (Fin D₀))) (fun c _ hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; exact hf c hc.1 hc.2),
    Finset.sum_pair (Ne.symm hb)]

private def diagCollapseGauge [NeZero D₀] (S : Finset (Fin D₀)) : Matrix (Fin D₀) (Fin D₀) ℂ :=
  fun p r ↦ if p = r then 1 else if p = 0 ∧ r ∈ S then 1 else 0

private def diagCollapseGaugeInv [NeZero D₀] (S : Finset (Fin D₀)) : Matrix (Fin D₀) (Fin D₀) ℂ :=
  fun p r ↦ if p = r then 1 else if p = 0 ∧ r ∈ S then -1 else 0

private theorem diagCollapseGauge_mul_inv [NeZero D₀] (S : Finset (Fin D₀)) :
    diagCollapseGauge S * diagCollapseGaugeInv S = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb
      rw [Finset.sum_eq_single (0 : Fin D₀) (fun c _ hc ↦ by simp [diagCollapseGaugeInv, hc])
        (by simp)]
      simp [diagCollapseGauge, diagCollapseGaugeInv]
    · by_cases hbS : b ∈ S
      · rw [sum_eq_pair_of_ne hb _ (fun c hc0 hcb ↦ by simp [diagCollapseGaugeInv, hc0, hcb])]
        simp [diagCollapseGauge, diagCollapseGaugeInv, Ne.symm hb, hbS]
      · rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [diagCollapseGaugeInv, hc, hbS]) (by simp)]
        simp [diagCollapseGauge, diagCollapseGaugeInv, Ne.symm hb, hbS]
  · rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [diagCollapseGauge, ha, Ne.symm hc]) (by simp)]
    simp [diagCollapseGauge, diagCollapseGaugeInv, ha]

private theorem diagCollapseGauge_rankOne_mul_inv [NeZero D₀] {S : Finset (Fin D₀)} (h0 : 0 ∈ S)
    {x : Fin D₀} (a b : Fin D₀) :
    (diagCollapseGauge S * (Matrix.of fun p r : Fin D₀ ↦ if r ∈ S ∧ p = x then (1 : ℂ) else 0) *
      diagCollapseGaugeInv S) a b = if b = 0 then diagCollapseGauge S a x else 0 := by
  have hPM : ∀ p r : Fin D₀,
      (diagCollapseGauge S *
          Matrix.of (fun u v : Fin D₀ ↦ if v ∈ S ∧ u = x then (1 : ℂ) else 0)) p r =
        if r ∈ S then diagCollapseGauge S p x else 0 := fun p r ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun c _ hc ↦ by simp [hc]) (by simp)]
    by_cases hr : r ∈ S <;> simp [hr]
  rw [Matrix.mul_apply]; simp_rw [hPM]
  by_cases hb : b = 0
  · subst hb
    rw [Finset.sum_eq_single (0 : Fin D₀) (fun c _ hc ↦ by simp [diagCollapseGaugeInv, hc])
      (by simp)]
    simp [diagCollapseGaugeInv, h0]
  · rw [ite_eq_right (fun h ↦ absurd h hb)]
    by_cases hbS : b ∈ S
    · rw [sum_eq_pair_of_ne hb _ (fun c hc0 hcb ↦ by simp [diagCollapseGaugeInv, hc0, hcb])]
      simp [diagCollapseGaugeInv, h0, hbS, Ne.symm hb]
    · refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hcb : c = b
      · subst hcb; simp [hbS]
      · simp [diagCollapseGaugeInv, hcb, hbS]

/-- If `W` on `Fin D₀ × Fin E ≃ Fin D` vanishes when the right `D₀`-coordinate lies outside `S`
(`0 ∈ S`), and on `S × S` equals `δ_{p, f(i, j)}` times `A (i, j)` with `f(i, j) ∈ S`, then `W` is
joined in `SameMPOSet W` to `padBond A D _`. -/
private theorem joinedIn_sameMPOSet_collapseDiagRankOne [NeZero D₀]
    (e : Fin D₀ × Fin E ≃ Fin D) (he0 : ∀ r : Fin E, (e (0, r) : ℕ) = (r : ℕ))
    (S : Finset (Fin D₀)) (h0 : 0 ∈ S)
    {W : MPOTensor q D} {A : MPOTensor q E} (f : Fin q × Fin q → Fin D₀)
    (hf : ∀ i j, f (i, j) ∈ S)
    (hvanish : ∀ i j p r q' s, q' ∉ S → W (i, j) (e (p, r)) (e (q', s)) = 0)
    (hdiag : ∀ i j p r q' s, p ∈ S → q' ∈ S →
      W (i, j) (e (p, r)) (e (q', s)) = if p = f (i, j) then A (i, j) r s else 0) :
    have hE : E ≤ D := by
      by_contra hlt; push Not at hlt
      have h := (e (0, ⟨D, hlt⟩)).isLt; rw [he0] at h; exact lt_irrefl D h
    JoinedIn (SameMPOSet W) W (padBond A D hE) := by
  intro hE
  let wS : Fin D → ℕ := fun a ↦ if (e.symm a).1 ∈ S then 0 else 1
  have htriS : IsLevelTriangular wS W := by
    intro i j β α hlt
    obtain ⟨⟨p, r⟩, rfl⟩ := e.surjective β; obtain ⟨⟨q', s⟩, rfl⟩ := e.surjective α
    simp only [wS, Equiv.symm_apply_apply] at hlt
    exact hvanish i j p r q' s fun hq ↦ by split_ifs at hlt <;> omega
  have h1 : JoinedIn (SameMPOSet W) W (levelDiag wS W) := joinedIn_sameMPOSet_levelDiag htriS
  set W₁ := levelDiag wS W
  have hW₁_entry : ∀ i j p r q' s,
      W₁ (i, j) (e (p, r)) (e (q', s)) =
        (if q' ∈ S ∧ p = f (i, j) then (1 : ℂ) else 0) * A (i, j) r s := by
    intro i j p r q' s; simp only [W₁, levelDiag, wS, Equiv.symm_apply_apply]
    by_cases hq : q' ∈ S <;> by_cases hp : p ∈ S
    · simp only [hp, hq, ↓reduceIte, true_and]; rw [hdiag i j p r q' s hp hq]; split_ifs <;> simp
    · simp [hp, hq, show p ≠ f (i, j) from fun h ↦ hp (h ▸ hf i j)]
    · simp [hp, hq]
    · simp [hp, hq, hvanish i j p r q' s hq]
  let P : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.reindex e e (diagCollapseGauge S ⊗ₖ (1 : Matrix (Fin E) (Fin E) ℂ))
  let Q : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.reindex e e (diagCollapseGaugeInv S ⊗ₖ (1 : Matrix (Fin E) (Fin E) ℂ))
  have hPQ : P * Q = 1 := by
    simp only [P, Q, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, diagCollapseGauge_mul_inv S,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hdetP : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, mul_eq_one_comm.mp hPQ⟩, rfl⟩
  have h2 : JoinedIn (SameMPOSet W) W₁ (virtualSandwich P W₁ Q) := by
    rw [← Matrix.inv_eq_right_inv hPQ]
    exact (joinedIn_sameMPOSet_virtualSandwich W₁ hdetP).mono fun X hX N hN ↦
      (hX N hN).trans (h1.target_mem N hN)
  set W₂ := virtualSandwich P W₁ Q
  have hW₂_entry : ∀ i j p r q' s,
      W₂ (i, j) (e (p, r)) (e (q', s)) =
        if q' = 0 then diagCollapseGauge S p (f (i, j)) * A (i, j) r s else 0 := by
    intro i j p r q' s
    let R : Matrix (Fin D₀) (Fin D₀) ℂ :=
      Matrix.of fun u v ↦ if v ∈ S ∧ u = f (i, j) then (1 : ℂ) else 0
    have hW₁_eq : W₁ (i, j) = Matrix.reindex e e (R ⊗ₖ A (i, j)) := by
      ext β α; obtain ⟨⟨p', r'⟩, rfl⟩ := e.surjective β; obtain ⟨⟨q'', s'⟩, rfl⟩ := e.surjective α
      simp [R, hW₁_entry, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
    have hsand : W₂ (i, j) =
        Matrix.reindex e e ((diagCollapseGauge S * R * diagCollapseGaugeInv S) ⊗ₖ A (i, j)) := by
      simp only [W₂, virtualSandwich_apply, hW₁_eq, P, Q, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hsand]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply]
    dsimp only [R]; rw [diagCollapseGauge_rankOne_mul_inv h0]; split_ifs <;> simp
  let w0 : Fin D → ℕ := fun a ↦ if (e.symm a).1 = 0 then 0 else 1
  have htri0 : IsLevelTriangular w0 W₂ := by
    intro i j β α hlt
    obtain ⟨⟨p, r⟩, rfl⟩ := e.surjective β; obtain ⟨⟨q', s⟩, rfl⟩ := e.surjective α
    simp only [w0, Equiv.symm_apply_apply] at hlt
    rw [hW₂_entry, ite_eq_right fun hq ↦ by split_ifs at hlt <;> omega]
  have h3 : JoinedIn (SameMPOSet W) W₂ (levelDiag w0 W₂) :=
    (joinedIn_sameMPOSet_levelDiag htri0).mono fun X hX N hN ↦
      (hX N hN).trans (h2.target_mem N hN)
  have hfinal : levelDiag w0 W₂ = padBond A D hE := by
    funext ⟨i, j⟩; ext β α
    obtain ⟨⟨p, r⟩, rfl⟩ := e.surjective β; obtain ⟨⟨q', s⟩, rfl⟩ := e.surjective α
    rw [padBond_apply]
    have hlt_iff : ∀ (u : Fin D₀) (v : Fin E), ((e (u, v) : ℕ) < E) ↔ u = 0 := fun u v ↦
      ⟨fun hlt ↦ (Prod.mk.inj (e.injective (Fin.ext (he0 ⟨_, hlt⟩)))).1.symm,
       fun hu ↦ hu ▸ (he0 v).symm ▸ v.isLt⟩
    simp only [levelDiag, w0, Equiv.symm_apply_apply]
    by_cases hp : p = 0 <;> by_cases hq : q' = 0
    · subst hp; subst hq
      have hrE : (e (0, r) : ℕ) < E := (hlt_iff 0 r).mpr rfl
      have hsE : (e (0, s) : ℕ) < E := (hlt_iff 0 s).mpr rfl
      have hP0 : diagCollapseGauge S 0 (f (i, j)) = 1 := by simp [diagCollapseGauge, hf i j]
      simp only [hW₂_entry, hrE, hsE, hP0, one_mul, ↓reduceIte, ↓reduceDIte]
      exact congrArg₂ (A (i, j)) (Fin.ext (he0 r)).symm (Fin.ext (he0 s)).symm
    · simp [hp, hq, (hlt_iff q' s).not.mpr hq]
    · simp [hp, hq, (hlt_iff p r).not.mpr hp]
    · simp [hp, hq, hW₂_entry, (hlt_iff p r).not.mpr hp]
  rw [← hfinal]; exact h1.trans (h2.trans h3)

end DiagRankOneCollapse

/-! ### Three-spin site coordinates and local swap layers -/

private theorem finProdFin_div_mod {m n : ℕ} (x : Fin (m * n)) :
    finProdFinEquiv (x.divNat, x.modNat) = x :=
  finProdFinEquiv.apply_symm_apply x

/-- A triple of labels in `Fin d` as one label. -/
def tripleEquiv (d : ℕ) : (Fin d × Fin d) × Fin d ≃ Fin (d * d * d) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin d))).trans finProdFinEquiv

private theorem tripleEquiv_symm_eq {d : ℕ} (x : Fin (d * d * d)) :
    tripleEquiv d ((x.divNat.divNat, x.divNat.modNat), x.modNat) = x := by
  simp only [tripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, finProdFin_div_mod]

private def assocTripleEquiv (d : ℕ) : Fin d × (Fin d × Fin d) ≃ Fin (d * d * d) :=
  (Equiv.prodAssoc (Fin d) (Fin d) (Fin d)).symm.trans (tripleEquiv d)

private def configTripleEquiv (N d : ℕ) :
    ((Fin N → Fin d) × (Fin N → Fin d)) × (Fin N → Fin d) ≃ (Fin N → Fin (d * d * d)) where
  toFun p n := tripleEquiv d ((p.1.1 n, p.1.2 n), p.2 n)
  invFun σ :=
    ((fun n ↦ (σ n).divNat.divNat, fun n ↦ (σ n).divNat.modNat), fun n ↦ (σ n).modNat)
  left_inv p := by ext n <;> simp [tripleEquiv]
  right_inv σ := funext fun n ↦ tripleEquiv_symm_eq (σ n)

/-- Physical configurations of the triple shift, regrouped into the middle factors and the pairs
that cross a bond. -/
def crossPairEquiv (N d : ℕ) :
    (Fin N → Fin (d * d * d)) ≃ (Fin N → Fin d) × (Fin N → Fin d × Fin d) where
  toFun σ :=
    (fun n ↦ (σ n).divNat.modNat,
      fun n ↦ ((σ n).modNat, (σ (finRotate N n)).divNat.divNat))
  invFun p n := tripleEquiv d (((p.2 ((finRotate N).symm n)).2, p.1 n), (p.2 n).1)
  left_inv σ := funext fun n ↦ by
    dsimp only; rw [Equiv.apply_symm_apply]; exact tripleEquiv_symm_eq (σ n)
  right_inv p := by
    ext n
    · simp [tripleEquiv]
    · simp [tripleEquiv]
    · dsimp only [tripleEquiv]
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
        MPSTensor.finProdFinEquiv_divNat, Equiv.symm_apply_apply]

/-- The nearest-neighbor crossed two-spin gate layer acting on `(a_n, s₁_{n+1})` with `G` at
every site `n` and the identity on the second physical species.

This is the reversed crossed-swap layer $S^{1,a}_{-}$ of
`docs/paper-gaps/mpu_ancilla_three_swap_orientation.tex`, generalized to an arbitrary two-spin
matrix `G`. Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`,
lines 2210--2235. -/
noncomputable def ancillaCrossLayer (N d : ℕ) (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin N → Fin (d * d * d)) (Fin N → Fin (d * d * d)) ℂ :=
  Matrix.reindex (crossPairEquiv N d).symm (crossPairEquiv N d).symm
    ((1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) ⊗ₖ Matrix.piKronecker fun _ : Fin N ↦ G)

private theorem ancillaCrossLayer_apply (N d : ℕ)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (σ τ : Fin N → Fin (d * d * d)) :
    ancillaCrossLayer N d G σ τ =
      (if (fun n ↦ (σ n).divNat.modNat) = (fun n ↦ (τ n).divNat.modNat) then 1 else 0) *
        ∏ n : Fin N,
          G ((σ n).modNat, (σ (finRotate N n)).divNat.divNat)
            ((τ n).modNat, (τ (finRotate N n)).divNat.divNat) := by
  simp [ancillaCrossLayer, crossPairEquiv, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.piKronecker_apply]

private theorem ancillaCrossLayer_mem_unitaryGroup (N d : ℕ)
    {G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hG : G ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    ancillaCrossLayer N d G ∈ Matrix.unitaryGroup (Fin N → Fin (d * d * d)) ℂ :=
  Matrix.reindex_mem_unitaryGroup _ _
    (Matrix.kronecker_mem_unitary (one_mem _)
      (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦ hG))

private theorem ancillaCrossLayer_conjTranspose (N d : ℕ)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (ancillaCrossLayer N d G)ᴴ = ancillaCrossLayer N d Gᴴ := by
  simp [ancillaCrossLayer, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_piKronecker]

private theorem ancillaCrossLayer_transpose (N d : ℕ)
    (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (ancillaCrossLayer N d G)ᵀ = ancillaCrossLayer N d Gᵀ := by
  rw [ancillaCrossLayer, Matrix.transpose_reindex, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one, Matrix.transpose_piKronecker]
  rfl

private noncomputable def ancillaSwap₂aPath (d : ℕ) (x : ℝ) :
    Matrix (Fin (d * d * d)) (Fin (d * d * d)) ℂ :=
  Matrix.reindex (assocTripleEquiv d) (assocTripleEquiv d)
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.swapPath d x)

private noncomputable def ancillaLocalPath (d : ℕ) (x : ℝ) :
    Matrix (Fin (d * d * d)) (Fin (d * d * d)) ℂ :=
  ancillaSwap₂aPath d x * physicalIdMatrix (swapPathFin d x) d

private theorem ancillaLocalPath_mem_unitaryGroup (d : ℕ) (x : ℝ) :
    ancillaLocalPath d x ∈ Matrix.unitaryGroup (Fin (d * d * d)) ℂ :=
  mul_mem
    (Matrix.reindex_mem_unitaryGroup _ _
      (Matrix.kronecker_mem_unitary (one_mem _) (Matrix.swapPath_mem_unitaryGroup d x)))
    (physicalIdMatrix_mem_unitaryGroup _ d (swapPathFin_mem_unitaryGroup d x))

private theorem continuous_ancillaLocalPath (d : ℕ) : Continuous (ancillaLocalPath d) := by
  have hk1 : Continuous fun x : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.swapPath d x := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.kroneckerMap_apply]
    exact continuous_const.mul ((Matrix.continuous_swapPath d).matrix_elem a.2 b.2)
  have hk2 : Continuous fun x : ℝ ↦ swapPathFin d x ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.kroneckerMap_apply]
    exact ((continuous_swapPathFin d).matrix_elem a.1 b.1).mul continuous_const
  exact (hk1.matrix_reindex (assocTripleEquiv d) (assocTripleEquiv d)).matrix_mul
    (hk2.matrix_reindex finProdFinEquiv finProdFinEquiv)

private theorem ancillaLocalPath_zero (d : ℕ) : ancillaLocalPath d 0 = 1 := by
  have h1 : ancillaSwap₂aPath d 0 = 1 := by simp [ancillaSwap₂aPath]
  have h2 : swapPathFin d 0 = 1 := by simp [swapPathFin]
  rw [ancillaLocalPath, h1, h2, physicalIdMatrix_one, Matrix.one_mul]

private theorem ancillaLocalPath_one_apply (d : ℕ) (i₁ i₂ ia j₁ j₂ ja : Fin d) :
    ancillaLocalPath d 1 (tripleEquiv d ((i₁, i₂), ia)) (tripleEquiv d ((j₁, j₂), ja)) =
      if i₁ = j₂ ∧ i₂ = ja ∧ ia = j₁ then 1 else 0 := by
  have hswap1 : swapPathFin d 1 = shiftPhysicalSwap d := by
    ext a b; obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp [swapPathFin, Matrix.swapMatrix_apply]
  have h2a : ∀ k₁ k₂ ka : Fin d,
      ancillaSwap₂aPath d 1 (tripleEquiv d ((i₁, i₂), ia)) (tripleEquiv d ((k₁, k₂), ka)) =
        if i₁ = k₁ ∧ i₂ = ka ∧ ia = k₂ then 1 else 0 := fun k₁ k₂ ka ↦ by
    simp only [ancillaSwap₂aPath, assocTripleEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.swapPath_one, Matrix.swapMatrix_apply]
    by_cases h₁ : i₁ = k₁ <;> by_cases h₂ : i₂ = ka <;> by_cases h₃ : ia = k₂ <;> simp [h₁, h₂, h₃]
  rw [ancillaLocalPath, hswap1, Matrix.mul_apply,
    Finset.sum_eq_single (tripleEquiv d ((i₁, ia), i₂)) (fun k _ hk ↦ by
      obtain ⟨⟨⟨k₁, k₂⟩, ka⟩, rfl⟩ := (tripleEquiv d).surjective k; rw [h2a]
      have hne : ¬(i₁ = k₁ ∧ i₂ = ka ∧ ia = k₂) := by rintro ⟨rfl, rfl, rfl⟩; exact hk rfl
      simp [hne]) (by simp), h2a]
  simp only [tripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, physicalIdMatrix_apply, shiftPhysicalSwap_apply, and_self, ↓reduceIte, one_mul]
  by_cases h₁ : i₁ = j₂ <;> by_cases h₂ : i₂ = ja <;> by_cases h₃ : ia = j₁ <;> simp [h₁, h₂, h₃]

private theorem ancillaLocalPath_one_conjTranspose_eq_transpose (d : ℕ) :
    (ancillaLocalPath d 1)ᴴ = (ancillaLocalPath d 1)ᵀ := by
  ext a b; obtain ⟨⟨⟨i₁, i₂⟩, ia⟩, rfl⟩ := (tripleEquiv d).surjective a
  obtain ⟨⟨⟨j₁, j₂⟩, ja⟩, rfl⟩ := (tripleEquiv d).surjective b
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, ancillaLocalPath_one_apply]
  split_ifs <;> simp

/-! ### The crossed-swap sandwich tensor and its periodic operators -/

/-- The bond-dimension-$d^4$ MPO tensor whose periodic operator on every nonempty ring is
`ancillaCrossLayer N d G * (ancillaSwapMatrix d d)^{⊗N} * ancillaCrossLayer N d H`.

The bond space `Fin ((d * d) * (d * d))` is ordered so that the outer `Fin (d * d)` holds the
ancilla-reduction indices `(p₁, p₂)` and the inner `Fin (d * d)` holds the virtual indices
`(r₁, r₂)` of $\widetilde{\mathcal U}_2$.

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235, with the
crossed-swap orientation of `docs/paper-gaps/mpu_ancilla_three_swap_orientation.tex`. -/
def ancillaCrossSandwich (d : ℕ) (G H : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    MPOTensor (d * d * d) ((d * d) * (d * d)) :=
  fun (i, j) α β ↦
    let i₁ := i.divNat.divNat; let i₂ := i.divNat.modNat; let ia := i.modNat
    let j₁ := j.divNat.divNat; let j₂ := j.divNat.modNat; let ja := j.modNat
    let p₁ := α.divNat.divNat; let p₂ := α.divNat.modNat
    let r₁ := α.modNat.divNat; let r₂ := α.modNat.modNat
    let q₁ := β.divNat.divNat; let q₂ := β.divNat.modNat
    let s₁ := β.modNat.divNat; let s₂ := β.modNat.modNat
    if i₁ = p₁ ∧ j₁ = p₂ ∧ j₂ = r₁ ∧ i₂ = r₂ then
      ∑ ka : Fin d, G (ia, q₁) (ka, s₁) * H (ka, s₂) (ja, q₂)
    else 0

private theorem continuous_ancillaCrossSandwich (d : ℕ) :
    Continuous fun p : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ×
        Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ ↦
      ancillaCrossSandwich d p.1 p.2 := by
  refine continuous_pi fun ⟨i, j⟩ ↦ continuous_pi fun α ↦ continuous_pi fun β ↦ ?_
  unfold ancillaCrossSandwich; dsimp only; split_ifs
  · fun_prop
  · exact continuous_const

/-- Exact finite-chain operator of `ancillaCrossSandwich d G H` on every nonempty ring.

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235. -/
theorem mpo_ancillaCrossSandwich (d : ℕ) (G H : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (N : ℕ) [NeZero N] :
    mpo (ancillaCrossSandwich d G H) N =
      ancillaCrossLayer N d G *
        (Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) *
        ancillaCrossLayer N d H := by
  ext σ τ
  let g₀ : Fin N → Fin ((d * d) * (d * d)) := fun n ↦
    finProdFinEquiv
      (finProdFinEquiv ((σ n).divNat.divNat, (τ n).divNat.divNat),
        finProdFinEquiv ((τ n).divNat.modNat, (σ n).divNat.modNat))
  have hlhs : mpo (ancillaCrossSandwich d G H) N σ τ =
      ∏ n : Fin N, ∑ ka : Fin d,
        G ((σ n).modNat, (σ (finRotate N n)).divNat.divNat)
          (ka, (τ (finRotate N n)).divNat.modNat) *
        H (ka, (σ (finRotate N n)).divNat.modNat)
          ((τ n).modNat, (τ (finRotate N n)).divNat.divNat) := by
    rw [mpo_apply_eq_prod_of_forced_bond _ σ τ g₀]
    · refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hrot : n + 1 = finRotate N n := (finRotate_apply n).symm
      simp only [ancillaCrossSandwich, g₀, hrot, MPSTensor.finProdFinEquiv_divNat,
        MPSTensor.finProdFinEquiv_modNat, and_self, ↓reduceIte]
    · intro g hg
      obtain ⟨n, hn⟩ := Function.ne_iff.mp hg
      refine ⟨n, ?_⟩; simp only [ancillaCrossSandwich]
      split_ifs with hcond
      · exfalso; apply hn
        have hgn : g n = finProdFinEquiv
            (finProdFinEquiv ((g n).divNat.divNat, (g n).divNat.modNat),
              finProdFinEquiv ((g n).modNat.divNat, (g n).modNat.modNat)) := by
          simp only [finProdFin_div_mod]
        rw [hgn, ← hcond.1, ← hcond.2.1, ← hcond.2.2.1, ← hcond.2.2.2]
      · rfl
  rw [hlhs]
  have hmid : ∀ k : Fin N → Fin (d * d * d),
      ((Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) *
          ancillaCrossLayer N d H) k τ =
        ancillaCrossLayer N d H
          (fun n ↦ tripleEquiv d (((k n).divNat.modNat, (k n).divNat.divNat), (k n).modNat))
          τ := by
    intro k
    let k' : Fin N → Fin (d * d * d) := fun n ↦
      tripleEquiv d (((k n).divNat.modNat, (k n).divNat.divNat), (k n).modNat)
    rw [Matrix.mul_apply, Finset.sum_eq_single k' (fun m _ hm ↦ by
        obtain ⟨n, hn⟩ := Function.ne_iff.mp hm
        have h0 : (Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) k m = 0 := by
          rw [Matrix.piKronecker_apply]; refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
          rw [← tripleEquiv_symm_eq (k n), ← tripleEquiv_symm_eq (m n)]
          simp only [ancillaSwapMatrix, tripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Prod.map_apply, physicalIdMatrix_apply, shiftPhysicalSwap_apply]
          split_ifs with h12 h3
          · exfalso; apply hn; rw [← tripleEquiv_symm_eq (m n)]
            simp only [k', ← h12.1, ← h12.2, ← h3]
          all_goals simp
        rw [h0, zero_mul]) (by simp)]
    have hswap : (Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) k k' = 1 := by
      rw [Matrix.piKronecker_apply]; refine Finset.prod_eq_one fun n _ ↦ ?_
      nth_rewrite 1 [← tripleEquiv_symm_eq (k n)]
      simp [k', ancillaSwapMatrix, tripleEquiv, physicalIdMatrix_apply, shiftPhysicalSwap_apply]
    rw [hswap, one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [hmid, ancillaCrossLayer_apply]
  rw [← (configTripleEquiv N d).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single (fun n ↦ (τ n).divNat.modNat) (fun k₁ _ hk₁ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [configTripleEquiv, tripleEquiv, hk₁]) (by simp),
    Finset.sum_eq_single (fun n ↦ (σ n).divNat.modNat) (fun k₂ _ hk₂ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        simp [configTripleEquiv, tripleEquiv, Ne.symm hk₂]) (by simp),
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ka _ ↦ ?_
  simp [configTripleEquiv, tripleEquiv, Finset.prod_mul_distrib]

/-! ### The two symmetric paths and their endpoint reductions -/

private noncomputable def ancillaDaggerPath (d : ℕ) (x : ℝ) :
    MPOTensor (d * d * d) ((d * d) * (d * d)) :=
  braRightMul
    (ketLeftMul (ancillaCrossSandwich d (Matrix.swapPath d x) (Matrix.swapPath d x)ᴴ)
      (ancillaLocalPath d x))
    (ancillaLocalPath d x)ᴴ

private noncomputable def ancillaTransposePath (d : ℕ) (x : ℝ) :
    MPOTensor (d * d * d) ((d * d) * (d * d)) :=
  braRightMul
    (ketLeftMul (ancillaCrossSandwich d (Matrix.swapPath d x) (Matrix.swapPath d x)ᵀ)
      (ancillaLocalPath d x))
    (ancillaLocalPath d x)ᵀ

private theorem continuous_braRightMul_ketLeftMul {q D : ℕ} {T : Type*} [TopologicalSpace T]
    {M : T → MPOTensor q D} {P Q : T → Matrix (Fin q) (Fin q) ℂ}
    (hM : Continuous M) (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun t ↦ braRightMul (ketLeftMul (M t) (P t)) (Q t) := by
  unfold braRightMul ketLeftMul; fun_prop

private theorem ancillaDaggerPath_zero (d : ℕ) :
    ancillaDaggerPath d 0 = ancillaCrossSandwich d 1 1 := by
  funext ⟨i, j⟩
  simp [ancillaDaggerPath, ancillaLocalPath_zero, braRightMul, ketLeftMul, Matrix.one_apply]

private theorem ancillaTransposePath_zero (d : ℕ) :
    ancillaTransposePath d 0 = ancillaCrossSandwich d 1 1 := by
  funext ⟨i, j⟩
  simp [ancillaTransposePath, ancillaLocalPath_zero, braRightMul, ketLeftMul, Matrix.one_apply]

private theorem ancillaTransposePath_one (d : ℕ) :
    ancillaTransposePath d 1 = ancillaDaggerPath d 1 := by
  have hs : (Matrix.swapMatrix d)ᴴ = (Matrix.swapMatrix d)ᵀ := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp [Matrix.swapMatrix_apply]
  simp only [ancillaTransposePath, ancillaDaggerPath, Matrix.swapPath_one, ← hs,
    ancillaLocalPath_one_conjTranspose_eq_transpose]

private theorem transpose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  have h1 := Matrix.mem_unitaryGroup_iff.mp hU; rw [Matrix.star_eq_conjTranspose] at h1
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  calc (Uᵀ)ᴴ * Uᵀ = (U * Uᴴ)ᵀ := (Matrix.transpose_mul U Uᴴ).symm
    _ = 1 := by rw [h1, Matrix.transpose_one]

private theorem ancillaDaggerPath_mem (d : ℕ) (x : ℝ) :
    IsMPU (ancillaDaggerPath d x) ∧
      IsInvariantUnderSymmetry (daggerSymmetry (Fin (d * d * d))) (ancillaDaggerPath d x) := by
  have hS : (ancillaSwapMatrix d d)ᴴ = ancillaSwapMatrix d d := by
    simp only [ancillaSwapMatrix, physicalIdMatrix_conjTranspose, shiftPhysicalSwap,
      Matrix.conjTranspose_permMatrix, Equiv.Perm.inv_def, bondPairSwapEquiv_symm]
  have hmpo : ∀ (N : ℕ) [NeZero N], mpo (ancillaDaggerPath d x) N =
      ((Matrix.piKronecker fun _ : Fin N ↦ ancillaLocalPath d x) *
          ancillaCrossLayer N d (Matrix.swapPath d x)) *
        (Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) *
        ((Matrix.piKronecker fun _ : Fin N ↦ ancillaLocalPath d x) *
          ancillaCrossLayer N d (Matrix.swapPath d x))ᴴ := fun N _ ↦ by
    simp only [ancillaDaggerPath, mpo_braRightMul, mpo_ketLeftMul, mpo_ancillaCrossSandwich,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_piKronecker, ancillaCrossLayer_conjTranspose,
      Matrix.mul_assoc]
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have : NeZero N := ⟨by omega⟩
    have hU := mul_mem
      (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦ ancillaLocalPath_mem_unitaryGroup d x)
      (ancillaCrossLayer_mem_unitaryGroup N d (Matrix.swapPath_mem_unitaryGroup d x))
    rw [hmpo N]
    exact mul_mem (mul_mem hU (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦
      physicalIdMatrix_mem_unitaryGroup _ d (shiftPhysicalSwap_mem_unitaryGroup d)))
      (Unitary.star_mem hU)
  · have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    change (mpo (ancillaDaggerPath d x) N)ᴴ = mpo (ancillaDaggerPath d x) N
    rw [hmpo N]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_piKronecker, hS, Matrix.mul_assoc]

private theorem ancillaTransposePath_mem (d : ℕ) (x : ℝ) :
    IsMPU (ancillaTransposePath d x) ∧
      IsInvariantUnderSymmetry (transposeSymmetry (Fin (d * d * d)))
        (ancillaTransposePath d x) := by
  have hS : (ancillaSwapMatrix d d)ᵀ = ancillaSwapMatrix d d := by
    simp only [ancillaSwapMatrix, physicalIdMatrix_transpose, shiftPhysicalSwap,
      Matrix.transpose_permMatrix, Equiv.Perm.inv_def, bondPairSwapEquiv_symm]
  have hmpo : ∀ (N : ℕ) [NeZero N], mpo (ancillaTransposePath d x) N =
      ((Matrix.piKronecker fun _ : Fin N ↦ ancillaLocalPath d x) *
          ancillaCrossLayer N d (Matrix.swapPath d x)) *
        (Matrix.piKronecker fun _ : Fin N ↦ ancillaSwapMatrix d d) *
        ((Matrix.piKronecker fun _ : Fin N ↦ ancillaLocalPath d x) *
          ancillaCrossLayer N d (Matrix.swapPath d x))ᵀ := fun N _ ↦ by
    simp only [ancillaTransposePath, mpo_braRightMul, mpo_ketLeftMul, mpo_ancillaCrossSandwich,
      Matrix.transpose_mul, ancillaCrossLayer_transpose, Matrix.transpose_piKronecker,
      Matrix.mul_assoc]
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · have : NeZero N := ⟨by omega⟩
    have hU := mul_mem
      (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦ ancillaLocalPath_mem_unitaryGroup d x)
      (ancillaCrossLayer_mem_unitaryGroup N d (Matrix.swapPath_mem_unitaryGroup d x))
    rw [hmpo N]
    exact mul_mem (mul_mem hU (Matrix.piKronecker_mem_unitaryGroup fun _ : Fin N ↦
      physicalIdMatrix_mem_unitaryGroup _ d (shiftPhysicalSwap_mem_unitaryGroup d)))
      (transpose_mem_unitaryGroup hU)
  · have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    change (mpo (ancillaTransposePath d x) N)ᵀ = mpo (ancillaTransposePath d x) N
    rw [hmpo N]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_piKronecker, hS, Matrix.mul_assoc]

private theorem ketLeftMul_shiftPhysicalSwap_apply' {d D : ℕ} (U : MPOTensor (d * d) D)
    (i₁ i₂ : Fin d) (j : Fin (d * d)) (α β : Fin D) :
    ketLeftMul U (shiftPhysicalSwap d) (finProdFinEquiv (i₁, i₂), j) α β =
      U (finProdFinEquiv (i₂, i₁), j) α β := by
  simp only [ketLeftMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (finProdFinEquiv (i₂, i₁)) (fun k _ hk ↦ by
      obtain ⟨⟨k₁, k₂⟩, rfl⟩ := finProdFinEquiv.surjective k
      have hne : ¬(i₁ = k₂ ∧ i₂ = k₁) := fun ⟨h1, h2⟩ ↦ hk (by simp [h1, h2])
      simp [shiftPhysicalSwap_apply, hne]) (by simp)]
  simp [shiftPhysicalSwap_apply]

/-- Endpoint `x = 0`: `ancillaCrossSandwich d 1 1` reduces in `SameMPOSet` to the bond padding of
`tensorPhysicalId (shiftExampleTildeU₁ d) d`. -/
private theorem joinedIn_sameMPOSet_ancillaEndpoint_zero (d : ℕ) [NeZero d] :
    JoinedIn (SameMPOSet (ancillaCrossSandwich d 1 1))
      (ancillaCrossSandwich d 1 1)
      (padBond (tensorPhysicalId (shiftExampleTildeU₁ d) d) ((d * d) * (d * d))
        (Nat.one_le_iff_ne_zero.mpr (by have := NeZero.pos d; positivity))) := by
  let D := (d * d) * (d * d)
  have : NeZero D := ⟨by have := NeZero.pos d; positivity⟩
  let e : Fin D × Fin 1 ≃ Fin D := finProdFinEquiv.trans (finCongr (Nat.mul_one D))
  have he0 : ∀ r : Fin 1, (e (0, r) : ℕ) = (r : ℕ) := fun r ↦ by simp [e, finProdFinEquiv]
  let S : Finset (Fin D) := Finset.univ.filter fun p ↦ p.divNat = p.modNat
  have h0S : (0 : Fin D) ∈ S := by simp [S, Fin.divNat, Fin.modNat]
  let f : Fin (d * d * d) × Fin (d * d * d) → Fin D := fun (i, _) ↦
    finProdFinEquiv (i.divNat, i.divNat)
  have hf : ∀ i j, f (i, j) ∈ S := fun i j ↦ by simp [S, f]
  have htildeU₁ : ∀ i j : Fin (d * d * d),
      tensorPhysicalId (shiftExampleTildeU₁ d) d (i, j) 0 0 =
        if i.divNat.divNat = j.divNat.modNat ∧ i.divNat.modNat = j.divNat.divNat ∧
            i.modNat = j.modNat then 1 else 0 := fun i j ↦ by
    nth_rewrite 1 [← tripleEquiv_symm_eq i, ← tripleEquiv_symm_eq j]
    simp only [tripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, tensorPhysicalId_apply, shiftExampleTildeU₁,
      ketLeftMul_shiftPhysicalSwap_apply', shiftExampleU₁_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq]
    by_cases h1 : i.divNat.divNat = j.divNat.modNat <;>
      by_cases h2 : i.divNat.modNat = j.divNat.divNat <;>
      by_cases h3 : i.modNat = j.modNat <;> simp [h1, h2, h3]
  have hsum1 : ∀ ia ja q₁ q₂ s₁ s₂ : Fin d,
      (∑ ka : Fin d, (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ia, q₁) (ka, s₁) *
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (ka, s₂) (ja, q₂)) =
        if ia = ja ∧ q₁ = s₁ ∧ q₂ = s₂ then 1 else 0 := fun ia ja q₁ q₂ s₁ s₂ ↦ by
    rw [Finset.sum_eq_single ia (fun ka _ hka ↦ by simp [Matrix.one_apply, Ne.symm hka]) (by simp)]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases h1 : ia = ja <;> by_cases h2 : q₁ = s₁ <;> by_cases h3 : q₂ = s₂ <;>
      simp [h1, h2, h3, eq_comm]
  have hvanish : ∀ i j p r q' s, q' ∉ S →
      ancillaCrossSandwich d 1 1 (i, j) (e (p, r)) (e (q', s)) = 0 := by
    intro i j p r q' s hq
    have hqeq : e (q', s) = q' := Fin.ext (by simp [e, finProdFinEquiv, Subsingleton.elim s 0])
    rw [hqeq]; simp only [ancillaCrossSandwich, hsum1]
    split_ifs with h1 h2
    · exfalso; apply hq; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← finProdFin_div_mod q'.divNat, ← finProdFin_div_mod q'.modNat, h2.2.1, h2.2.2]
    all_goals rfl
  have hdiag : ∀ i j p r q' s, p ∈ S → q' ∈ S →
      ancillaCrossSandwich d 1 1 (i, j) (e (p, r)) (e (q', s)) =
        if p = f (i, j) then tensorPhysicalId (shiftExampleTildeU₁ d) d (i, j) r s else 0 := by
    intro i j p r q' s hp hq
    obtain rfl : r = 0 := Subsingleton.elim r 0; obtain rfl : s = 0 := Subsingleton.elim s 0
    have hpeq : e (p, 0) = p := Fin.ext (by simp [e, finProdFinEquiv])
    have hqeq : e (q', 0) = q' := Fin.ext (by simp [e, finProdFinEquiv])
    rw [hpeq, hqeq, htildeU₁]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    simp only [ancillaCrossSandwich, hsum1, hp, hq]
    by_cases hpf : p = f (i, j)
    · subst hpf
      simp only [f, MPSTensor.finProdFinEquiv_modNat, true_and, and_self, ↓reduceIte]
      by_cases h1 : i.divNat.divNat = j.divNat.modNat <;>
        by_cases h2 : i.divNat.modNat = j.divNat.divNat <;>
        by_cases h3 : i.modNat = j.modNat <;>
        simp [h1, h2, h3, Ne.symm]
    · rw [ite_eq_right (fun h ↦ absurd h hpf)]
      refine ite_eq_right fun hc ↦ hpf ?_
      calc p = finProdFinEquiv (p.divNat, p.modNat) := (finProdFin_div_mod p).symm
        _ = finProdFinEquiv (p.modNat, p.modNat) := by rw [hp]
        _ = finProdFinEquiv (i.divNat, i.divNat) := by
            have hpm : p.modNat = i.divNat := by
              rw [← finProdFin_div_mod p.modNat, ← finProdFin_div_mod i.divNat, hc.1, hc.2.2.2]
            rw [hpm]
  exact joinedIn_sameMPOSet_collapseDiagRankOne e he0 S h0S f hf hvanish hdiag

/-- Endpoint `x = 1`: `ancillaDaggerPath d 1` reduces in `SameMPOSet` to the bond padding of
`tensorPhysicalId (shiftExampleTildeU₂ d) d`. -/
private theorem joinedIn_sameMPOSet_ancillaEndpoint_one (d : ℕ) [NeZero d] :
    JoinedIn (SameMPOSet (ancillaDaggerPath d 1))
      (ancillaDaggerPath d 1)
      (padBond (tensorPhysicalId (shiftExampleTildeU₂ d) d) ((d * d) * (d * d))
        (Nat.le_mul_of_pos_left (d * d) (Nat.mul_pos (NeZero.pos d) (NeZero.pos d)))) := by
  have : NeZero (d * d) := ⟨by have := NeZero.pos d; positivity⟩
  let e : Fin (d * d) × Fin (d * d) ≃ Fin ((d * d) * (d * d)) := finProdFinEquiv
  have he0 : ∀ r : Fin (d * d), (e (0, r) : ℕ) = (r : ℕ) := fun r ↦ by simp [e, finProdFinEquiv]
  let S : Finset (Fin (d * d)) := Finset.univ.filter fun p ↦ p.divNat = p.modNat
  have h0S : (0 : Fin (d * d)) ∈ S := by simp [S, Fin.divNat, Fin.modNat]
  let f : Fin (d * d * d) × Fin (d * d * d) → Fin (d * d) := fun (i, _) ↦
    finProdFinEquiv (i.modNat, i.modNat)
  have hf : ∀ i j, f (i, j) ∈ S := fun i j ↦ by simp [S, f]
  have hW1_relabel : ∀ (i₁ i₂ ia j₁ j₂ ja : Fin d) (α β : Fin ((d * d) * (d * d))),
      ancillaDaggerPath d 1
          (tripleEquiv d ((i₁, i₂), ia), tripleEquiv d ((j₁, j₂), ja)) α β =
        ancillaCrossSandwich d (Matrix.swapMatrix d) (Matrix.swapMatrix d)
          (tripleEquiv d ((ia, i₁), i₂), tripleEquiv d ((ja, j₁), j₂)) α β := by
    intro i₁ i₂ ia j₁ j₂ ja α β
    simp only [ancillaDaggerPath, Matrix.swapPath_one, Matrix.swapMatrix_conjTranspose,
      braRightMul, ketLeftMul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (tripleEquiv d ((ja, j₁), j₂)) (fun k _ hk ↦ by
        obtain ⟨⟨⟨k₁, k₂⟩, ka⟩, rfl⟩ := (tripleEquiv d).surjective k
        have hne : ¬(j₁ = k₂ ∧ j₂ = ka ∧ ja = k₁) := fun ⟨h1, h2, h3⟩ ↦ hk (by simp [h1, h2, h3])
        simp [Matrix.conjTranspose_apply, ancillaLocalPath_one_apply, hne]) (by simp)]
    simp only [Matrix.conjTranspose_apply, ancillaLocalPath_one_apply, and_self, ↓reduceIte,
      star_one, one_mul]
    rw [Finset.sum_eq_single (tripleEquiv d ((ia, i₁), i₂)) (fun k _ hk ↦ by
        obtain ⟨⟨⟨k₁, k₂⟩, ka⟩, rfl⟩ := (tripleEquiv d).surjective k
        have hne : ¬(i₁ = k₂ ∧ i₂ = ka ∧ ia = k₁) := fun ⟨h1, h2, h3⟩ ↦ hk (by simp [h1, h2, h3])
        simp [ancillaLocalPath_one_apply, hne]) (by simp)]
    simp [ancillaLocalPath_one_apply]
  have hsumS : ∀ i₂ j₂ q₁ q₂ s₁ s₂ : Fin d,
      (∑ ka : Fin d, Matrix.swapMatrix d (i₂, q₁) (ka, s₁) *
        Matrix.swapMatrix d (ka, s₂) (j₂, q₂)) =
        if i₂ = s₁ ∧ j₂ = s₂ ∧ q₁ = q₂ then 1 else 0 := fun i₂ j₂ q₁ q₂ s₁ s₂ ↦ by
    rw [Finset.sum_eq_single q₁ (fun ka _ hka ↦ by simp [Matrix.swapMatrix_apply, Ne.symm hka])
      (by simp)]
    simp only [Matrix.swapMatrix_apply]
    by_cases h1 : i₂ = s₁ <;> by_cases h2 : j₂ = s₂ <;> by_cases h3 : q₁ = q₂ <;>
      simp [h1, h2, h3, eq_comm]
  have hW1_apply : ∀ (i₁ i₂ ia j₁ j₂ ja : Fin d) (p r q' s : Fin (d * d)),
      ancillaDaggerPath d 1
          (tripleEquiv d ((i₁, i₂), ia), tripleEquiv d ((j₁, j₂), ja))
          (e (p, r)) (e (q', s)) =
        if ia = p.divNat ∧ ja = p.modNat ∧ q'.divNat = q'.modNat ∧
            j₁ = r.divNat ∧ i₁ = r.modNat ∧ i₂ = s.divNat ∧ j₂ = s.modNat then 1 else 0 := by
    intro i₁ i₂ ia j₁ j₂ ja p r q' s; rw [hW1_relabel]
    simp only [ancillaCrossSandwich, tripleEquiv, e, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, hsumS, MPSTensor.finProdFinEquiv_divNat,
      MPSTensor.finProdFinEquiv_modNat]
    by_cases h1 : ia = p.divNat <;> by_cases h2 : ja = p.modNat <;>
      by_cases h3 : q'.divNat = q'.modNat <;> by_cases h4 : j₁ = r.divNat <;>
      by_cases h5 : i₁ = r.modNat <;> by_cases h6 : i₂ = s.divNat <;>
      by_cases h7 : j₂ = s.modNat <;> simp [h1, h2, h3, h4, h5, h6, h7]
  have htildeU₂ : ∀ (i₁ i₂ ia j₁ j₂ ja : Fin d) (r s : Fin (d * d)),
      tensorPhysicalId (shiftExampleTildeU₂ d) d
          (tripleEquiv d ((i₁, i₂), ia), tripleEquiv d ((j₁, j₂), ja)) r s =
        if ia = ja ∧ j₁ = r.divNat ∧ i₁ = r.modNat ∧ i₂ = s.divNat ∧ j₂ = s.modNat then
          1 else 0 := by
    intro i₁ i₂ ia j₁ j₂ ja r s
    simp only [tripleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, tensorPhysicalId_apply, shiftExampleTildeU₂,
      ketLeftMul_shiftPhysicalSwap_apply', shiftExampleU₂, tensorProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, finProdFinEquiv_symm_apply, Matrix.kroneckerMap_apply,
      leftShiftTensor, physicalAdjointTensor, rightShiftTensor_apply]
    by_cases h0 : ia = ja <;> by_cases h1 : j₁ = r.divNat <;> by_cases h2 : i₁ = r.modNat <;>
      by_cases h3 : i₂ = s.divNat <;> by_cases h4 : j₂ = s.modNat <;> simp [h0, h1, h2, h3, h4]
  have hvanish : ∀ i j p r q' s, q' ∉ S →
      ancillaDaggerPath d 1 (i, j) (e (p, r)) (e (q', s)) = 0 := by
    intro i j p r q' s hq
    obtain ⟨⟨⟨i₁, i₂⟩, ia⟩, rfl⟩ := (tripleEquiv d).surjective i
    obtain ⟨⟨⟨j₁, j₂⟩, ja⟩, rfl⟩ := (tripleEquiv d).surjective j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [hW1_apply]; simp [hq]
  have hdiag : ∀ i j p r q' s, p ∈ S → q' ∈ S →
      ancillaDaggerPath d 1 (i, j) (e (p, r)) (e (q', s)) =
        if p = f (i, j) then tensorPhysicalId (shiftExampleTildeU₂ d) d (i, j) r s else 0 := by
    intro i j p r q' s hp hq
    obtain ⟨⟨⟨i₁, i₂⟩, ia⟩, rfl⟩ := (tripleEquiv d).surjective i
    obtain ⟨⟨⟨j₁, j₂⟩, ja⟩, rfl⟩ := (tripleEquiv d).surjective j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rw [hW1_apply, htildeU₂]
    have hmod : (tripleEquiv d ((i₁, i₂), ia)).modNat = ia := by simp [tripleEquiv]
    by_cases hpf : p = f (tripleEquiv d ((i₁, i₂), ia), tripleEquiv d ((j₁, j₂), ja))
    · subst hpf
      simp only [f, hmod, MPSTensor.finProdFinEquiv_divNat, MPSTensor.finProdFinEquiv_modNat,
        true_and, hq, ↓reduceIte]
      by_cases h2 : ia = ja <;> simp [h2, eq_comm]
    · rw [ite_eq_right (fun h ↦ absurd h hpf)]
      refine ite_eq_right fun hc ↦ hpf ?_
      calc p = finProdFinEquiv (p.divNat, p.modNat) := (finProdFin_div_mod p).symm
        _ = finProdFinEquiv (p.divNat, p.divNat) := by rw [← hp]
        _ = finProdFinEquiv (ia, ia) := by rw [← hc.1]
        _ = f (tripleEquiv d ((i₁, i₂), ia), tripleEquiv d ((j₁, j₂), ja)) := by simp [f, hmod]
  exact joinedIn_sameMPOSet_collapseDiagRankOne e he0 S h0S f hf hvanish hdiag

private theorem ancillaStrictEquiv_of_path (d : ℕ) [NeZero d]
    (S : FiniteChainOperatorSymmetry (Fin (d * d * d))) (hpos : ∀ N ∈ S.applicable, 0 < N)
    (W : ℝ → MPOTensor (d * d * d) ((d * d) * (d * d))) (hW : Continuous W)
    (hmem : ∀ x, IsMPU (W x) ∧ IsInvariantUnderSymmetry S (W x))
    (h0 : W 0 = ancillaCrossSandwich d 1 1) (h1 : W 1 = ancillaDaggerPath d 1) :
    StrictlyEquivalentUnderSymmetry S
      (tensorPhysicalId (shiftExampleTildeU₁ d) d)
      (tensorPhysicalId (shiftExampleTildeU₂ d) d) (Equiv.refl _) := by
  have : NeZero (d * d) := ⟨by have := NeZero.pos d; positivity⟩
  have hle1 : 1 ≤ (d * d) * (d * d) :=
    Nat.one_le_iff_ne_zero.mpr (by have := NeZero.pos d; positivity)
  have hle2 : d * d ≤ (d * d) * (d * d) :=
    Nat.le_mul_of_pos_left (d * d) (Nat.mul_pos (NeZero.pos d) (NeZero.pos d))
  let s : Set (MPOTensor (d * d * d) ((d * d) * (d * d))) :=
    {X | IsMPU X ∧ IsInvariantUnderSymmetry S X}
  refine ⟨(shiftExampleTildeU₁_isMPU d).isMPUCanonicalForm_tensorPhysicalId
      (isMPUCanonicalForm_ketLeftMul _ (shiftExampleU₁CanonicalFormII d).isMPUCanonicalForm _
        (shiftPhysicalSwap_mem_unitaryGroup d)) (NeZero.pos d),
    (shiftExampleTildeU₂_isMPU d).isMPUCanonicalForm_tensorPhysicalId
      (isMPUCanonicalForm_ketLeftMul _ (shiftExampleU₂_isMPUCanonicalForm d) _
        (shiftPhysicalSwap_mem_unitaryGroup d)) (NeZero.pos d),
    (d * d) * (d * d), hle1, hle2, ?_⟩
  change JoinedIn s
    (padBond (tensorPhysicalId (shiftExampleTildeU₁ d) d) ((d * d) * (d * d)) hle1)
    (padBond (tensorPhysicalId (shiftExampleTildeU₂ d) d) ((d * d) * (d * d)) hle2)
  refine JoinedIn.trans (y := W 0) ?_ (JoinedIn.trans (y := W 1) ?_ ?_)
  · have hm0 := hmem 0; rw [h0] at hm0 ⊢
    exact (joinedIn_sameMPOSet_ancillaEndpoint_zero d).symm.mono fun X hX ↦
      isMPU_and_isInvariant_of_mpo_eq hpos hX hm0.1 hm0.2
  · exact JoinedIn.ofLine hW.continuousOn rfl rfl (by rintro _ ⟨x, -, rfl⟩; exact hmem x)
  · have hm1 := hmem 1; rw [h1] at hm1 ⊢
    exact (joinedIn_sameMPOSet_ancillaEndpoint_one d).mono fun X hX ↦
      isMPU_and_isInvariant_of_mpo_eq hpos hX hm1.1 hm1.2

-- The composite is stated first so that elaboration never unfolds `ancillaCrossSandwich`.
private theorem continuous_ancillaDaggerPath (d : ℕ) : Continuous (ancillaDaggerPath d) := by
  have h : Continuous fun x : ℝ ↦ (Matrix.swapPath d x, (Matrix.swapPath d x)ᴴ) :=
    (Matrix.continuous_swapPath d).prodMk (Matrix.continuous_swapPath d).matrix_conjTranspose
  have h' := continuous_braRightMul_ketLeftMul ((continuous_ancillaCrossSandwich d).comp' h)
    (continuous_ancillaLocalPath d) (continuous_ancillaLocalPath d).matrix_conjTranspose
  exact h'

private theorem continuous_ancillaTransposePath (d : ℕ) :
    Continuous (ancillaTransposePath d) := by
  have h : Continuous fun x : ℝ ↦ (Matrix.swapPath d x, (Matrix.swapPath d x)ᵀ) :=
    (Matrix.continuous_swapPath d).prodMk (Matrix.continuous_swapPath d).matrix_transpose
  have h' := continuous_braRightMul_ketLeftMul ((continuous_ancillaCrossSandwich d).comp' h)
    (continuous_ancillaLocalPath d) (continuous_ancillaLocalPath d).matrix_transpose
  exact h'

/-! ### Proposition `prop:U1-U2-equiv-ancillatrick` -/

/-- **Proposition `prop:U1-U2-equiv-ancillatrick`, time reversal.** After adjoining one
$d$-dimensional identity ancilla per site, $\widetilde U_1^{(N)}$ and $\widetilde U_2^{(N)}$ are
strictly equivalent under time reversal ($X^\dagger = X$ on every ring of positive length).

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235, with the
reversed crossed-swap orientation of `docs/paper-gaps/mpu_ancilla_three_swap_orientation.tex`. -/
theorem shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_dagger
    (d : ℕ) [NeZero d] :
    StrictlyEquivalentUnderSymmetry (daggerSymmetry (Fin (d * d * d)))
      (tensorPhysicalId (shiftExampleTildeU₁ d) d)
      (tensorPhysicalId (shiftExampleTildeU₂ d) d) (Equiv.refl _) :=
  ancillaStrictEquiv_of_path d (daggerSymmetry _) (fun _ hN ↦ hN) (ancillaDaggerPath d)
    (continuous_ancillaDaggerPath d) (ancillaDaggerPath_mem d) (ancillaDaggerPath_zero d) rfl

/-- **Proposition `prop:U1-U2-equiv-ancillatrick`, transposition.** After adjoining one
$d$-dimensional identity ancilla per site, $\widetilde U_1^{(N)}$ and $\widetilde U_2^{(N)}$ are
strictly equivalent under transposition ($X^{\mathsf T} = X$ on every ring of positive length).

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235, with the
reversed crossed-swap orientation of `docs/paper-gaps/mpu_ancilla_three_swap_orientation.tex`. -/
theorem shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_transpose
    (d : ℕ) [NeZero d] :
    StrictlyEquivalentUnderSymmetry (transposeSymmetry (Fin (d * d * d)))
      (tensorPhysicalId (shiftExampleTildeU₁ d) d)
      (tensorPhysicalId (shiftExampleTildeU₂ d) d) (Equiv.refl _) :=
  ancillaStrictEquiv_of_path d (transposeSymmetry _) (fun _ hN ↦ hN) (ancillaTransposePath d)
    (continuous_ancillaTransposePath d) (ancillaTransposePath_mem d) (ancillaTransposePath_zero d)
    (ancillaTransposePath_one d)

/-! ### Transport to `U₁` and `U₂` under swap-combined ancilla symmetries -/

private theorem ancillaBlockOne_of_strict {d Da Db : ℕ}
    {S : FiniteChainOperatorSymmetry (Fin (d * d * d))}
    {T : FiniteChainOperatorSymmetry (Fin 1 → Fin (d * d * d))}
    (hST : S.reindex (Equiv.funUnique (Fin 1) (Fin (d * d * d))) = T)
    {U : MPOTensor (d * d * d) Da} {V : MPOTensor (d * d * d) Db}
    (h : StrictlyEquivalentUnderSymmetry S U V (Equiv.refl _)) :
    StrictlyEquivalentUnderSymmetry T (U.blockOp 1) (V.blockOp 1) (Equiv.refl _) := by
  rw [blockOp_one_eq_reindexPhysical, blockOp_one_eq_reindexPhysical, ← hST]
  simpa only [Equiv.trans_refl, Equiv.self_trans_symm] using
    h.reindexPhysical (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _)

/-- After adjoining one $d$-dimensional identity ancilla per site (with blocking length `1`),
`U₁` and `U₂` are strictly equivalent under the specified ancilla-extended swap-combined
time-reversal symmetry.

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235, combined
with Lemma `lemma:sym-trafo-swap` as formalized in `SwapSymmetryStabilization`. -/
theorem shiftExampleU₁_exists_ancillaSwapDagger_equiv (d : ℕ) [NeZero d] :
    ∃ x > 0, ∃ k > 0,
      StrictlyEquivalentUnderSymmetry (ancillaSwapDaggerSymmetry d x k)
        ((tensorPhysicalId (shiftExampleU₁ d) x).blockOp k)
        ((tensorPhysicalId (shiftExampleU₂ d) x).blockOp k) (Equiv.refl _) :=
  (exists_strictlyEquivalentUnderSymmetry_ancillaSwapDagger_iff
    (shiftExampleU₁ d) (shiftExampleU₂ d)).mpr ⟨d, NeZero.pos d, 1, Nat.one_pos,
      ancillaBlockOne_of_strict
        (by
          simp only [FiniteChainOperatorSymmetry.reindex, daggerSymmetry]
          congr 1; funext N X; simp)
        (shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_dagger d)⟩

/-- After adjoining one $d$-dimensional identity ancilla per site (with blocking length `1`),
`U₁` and `U₂` are strictly equivalent under the specified ancilla-extended swap-combined
transposition symmetry.

Source: arXiv:1703.09188, Proposition `prop:U1-U2-equiv-ancillatrick`, lines 2210--2235, combined
with Lemma `lemma:sym-trafo-swap` as formalized in `SwapSymmetryStabilization`. -/
theorem shiftExampleU₁_exists_ancillaSwapTranspose_equiv (d : ℕ) [NeZero d] :
    ∃ x > 0, ∃ k > 0,
      StrictlyEquivalentUnderSymmetry (ancillaSwapTransposeSymmetry d x k)
        ((tensorPhysicalId (shiftExampleU₁ d) x).blockOp k)
        ((tensorPhysicalId (shiftExampleU₂ d) x).blockOp k) (Equiv.refl _) :=
  (exists_strictlyEquivalentUnderSymmetry_ancillaSwapTranspose_iff
    (shiftExampleU₁ d) (shiftExampleU₂ d)).mpr ⟨d, NeZero.pos d, 1, Nat.one_pos,
      ancillaBlockOne_of_strict
        (by
          simp only [FiniteChainOperatorSymmetry.reindex, transposeSymmetry]
          congr 1; funext N X; simp)
        (shiftExampleTildeU₁_tensorPhysicalId_strictlyEquivalentUnderSymmetry_transpose d)⟩

end MPOTensor
