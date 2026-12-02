/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.ControlledZ.ControlledZCombinedLSymbol
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsEndpoints
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolBlocking
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.MPOPointwiseGroundPathClass
import TNLean.MPS.Transfer.ReductionExistence

/-!
# General split-index MPS to MPO `L`-symbol bridge and gapped-path obstructions

This module establishes the general bridge between the split-index projective symmetry class of
any split-index matrix product state (SIMPS) and the relative matrix product operator (MPO) action
`L`-symbol cohomology class in `H²(ℤ₂ × ℤ₂, ℂˣ)` under `combinedFamily` (`∏ Z` and `∏ CZ`),
upgrading the hardcoded `stateTensor` computation to any normal MPS realizing any split-index
symmetric tensor `S`.

* `simpsToMPS`, `mpv_simpsToMPS`: canonical lifting of any split-index tensor `S` to bond
  dimension `2 * D_S` with `mpv (simpsToMPS S) = simpsState S N` for all `N ≥ 1`.
* `simpsActionData`, `simpsActionData_actV_eq_smul_fuseV`: explicit action caps `(V_g, W_g)` on
  `simpsToMPS S` satisfying `V_g * W_g = 1`, exact right pulling-through, and the exact tree
  identity `actV g h = (ω (h, g))⁻¹ • fuseV combinedFusionData g h`.
* `exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos`, `simps_relativeLSymbol_H2π_eq`,
  `simps_pair_relativeLSymbol_H2π_eq_zero_iff`: reduction transport to any normal MPS realizing
  `simpsState S`, identifying its relative `L`-symbol class against `zeroState` with `[ω]`.
* `not_exists_mpoPointwiseNormalMPSGroundPath_of_simps_H2π_ne` and its `blockFin` variants:
  blocking-invariant pointwise-normal bounded-bond Hamiltonian-path obstructions between normal
  realizations of arbitrary SIMPS tensors with distinct cohomology classes `[ω₁] ≠ [ω₂]`.

**Scope restriction (interior exact MPS ground lines):** The Hamiltonian-path obstructions apply to
uniformly gapped MPO-symmetric interaction paths admitting pointwise bounded-bond normal MPS ground
lines for `N ≥ 2` without tensor continuity or length-one hypotheses. Unrestricted non-MPS interior
gapped paths remain open; see `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`.

## References

* Stephen, arXiv:2404.15883, Section 6.3.
* Franco Rubio–Bochniak–Cirac, arXiv:2502.20257, Section `sec:CZ`, line 3970.
* Molnár–Ge–Schuch–Cirac, arXiv:1706.07329v2, Proposition 20 and Theorem 22.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 4, lines 1361–1390.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.LSymbolBlocking TNLean.MPS.MPOExactGroundPathClass
open TNLean.MPS.MPOPointwiseGroundPathClass

namespace ControlledZGauging

/-! ### Canonical MPS lifting of an arbitrary split-index tensor -/

/-- Canonical MPS lifting of a split-index tensor `S` to bond dimension `2 * D_S`: with
`Fin (2 * D_S)` identified with `Fin 2 × Fin D_S` via `finProdFinEquiv`, its entries are
`(simpsToMPS S i)_{(a, α), (b, β)} = δ_{a, i} S^{a, b}_{α, β}`.
Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
def simpsToMPS {D_S : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) :
    MPSTensor 2 (2 * D_S) :=
  fun i ↦ (Matrix.of fun (l r : Fin 2 × Fin D_S) ↦
    if l.1 = i then S l.1 r.1 l.2 r.2 else 0).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm

/-- Entrywise evaluation of `simpsToMPS S` in the `Fin 2 × Fin D_S` product bond coordinates. -/
theorem simpsToMPS_apply {D_S : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ)
    (i a b : Fin 2) (α β : Fin D_S) :
    simpsToMPS S i (finProdFinEquiv (a, α)) (finProdFinEquiv (b, β)) =
      if a = i then S a b α β else 0 := by
  simp [simpsToMPS]

private def simpsListProd {D_S : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) :
    Fin 2 → List (Fin 2) → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ
  | i, [], b => S i b
  | i, j :: w, b => S i j * simpsListProd S j w b

private theorem evalWord_simpsToMPS_cons {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) (i : Fin 2) (w : List (Fin 2)) :
    Kraus.evalWord (simpsToMPS S) (i :: w) =
      (Matrix.of fun (l r : Fin 2 × Fin D_S) ↦
        if l.1 = i then simpsListProd S i w r.1 l.2 r.2 else 0).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  induction w generalizing i with
  | nil =>
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, simpsToMPS, simpsListProd]
    congr 1; ext ⟨a, α⟩ ⟨b, β⟩; by_cases ha : a = i <;> simp [ha]
  | cons j w ih =>
    rw [Kraus.evalWord_cons, ih j, simpsToMPS,
      Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _]
    congr 1; ext ⟨a, α⟩ ⟨b, β⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, simpsListProd]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]

private theorem simpsListProd_ofFn {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ) {n : ℕ}
    (σ : Fin (n + 1) → Fin 2) (b : Fin 2) :
    simpsListProd S (σ 0) (List.ofFn fun k : Fin n ↦ σ k.succ) b =
      (List.ofFn fun k : Fin (n + 1) ↦
        S (σ k) (if h : k.val < n then σ ⟨k.val + 1, by omega⟩ else b)).prod := by
  induction n with
  | zero => simp [simpsListProd, List.ofFn_succ, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, simpsListProd, ih (fun k ↦ σ k.succ)]
    symm; rw [List.ofFn_succ, List.prod_cons]; congr 1
    apply congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right]; split_ifs <;> rfl

/-- The periodic matrix product vector of `simpsToMPS S` equals `simpsState S N` at every positive
ring length `N ≥ 1`. Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem mpv_simpsToMPS {D_S : ℕ} (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ)
    (N : ℕ) [NeZero N] :
    (mpv (simpsToMPS S) : (Fin N → Fin 2) → ℂ) = simpsState S N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  funext σ
  rw [mpv_eq, coeff_eq, List.ofFn_succ, evalWord_simpsToMPS_cons, Matrix.trace_submatrix_equiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (σ 0) (Finset.mem_univ _)]
  · simp only [↓reduceIte]
    change (simpsListProd S (σ 0) (List.ofFn fun k : Fin n ↦ σ k.succ) (σ 0)).trace =
      simpsState S (n + 1) σ
    rw [simpsListProd_ofFn, simpsState]
    apply congrArg Matrix.trace (congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_)))
    congr 1; split_ifs with hk
    · rw [show k + 1 = ⟨k.val + 1, by omega⟩ by
        simpa only [Fin.eta] using fin_add_one_val_of_lt (N := n + 1) (k := k.val) (by omega)]
    · have hkv : k.val = n := by have := k.isLt; omega
      rw [show k = ⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ from
        Fin.ext (by dsimp; omega), fin_last_add_one (N := n + 1)]; rfl
  · intro a _ ha; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ha]

/-- Any MPS tensor `A` realizing `simpsState S` at all positive lengths shares positive-length
matrix product vectors with `simpsToMPS S`. -/
theorem sameMPV₂Pos_simpsToMPS {D_S D_A : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ} {A : MPSTensor 2 D_A}
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N) :
    SameMPV₂Pos (simpsToMPS S) A := fun N hN σ ↦ by
  have : NeZero N := ⟨by omega⟩
  rw [congrFun (mpv_simpsToMPS S N) σ, congrFun (hEq N) σ]

private theorem list_prod_conj_of_symm {D_S : ℕ} (U : Matrix (Fin D_S) (Fin D_S) ℂ)
    {n : ℕ} (M : Fin n → Matrix (Fin D_S) (Fin D_S) ℂ) (c : Fin n → ℂ)
    (hstep : ∀ k, U * M k = c k • (M k * U)) :
    U * (List.ofFn M).prod = (∏ k, c k) • ((List.ofFn M).prod * U) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← Matrix.mul_assoc, hstep 0,
      Matrix.smul_mul, Matrix.mul_assoc, ih _ _ (fun k ↦ hstep k.succ),
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- Every split-index symmetric state `simpsToMPS S` is fixed by `combinedFamily` at every
positive length. -/
theorem fixesMPV_combinedFamily_of_isSplitIndexSymmetric {D_S : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω}
    (hS : IsSplitIndexSymmetric S ρ) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    FixesMPV (combinedFamily.tensor g) (simpsToMPS S) := fun N hN ↦ by
  have : NeZero N := ⟨by omega⟩
  rw [mpv_simpsToMPS S N, mpo_combinedFamily g]
  funext σ; rw [Matrix.mulVec_diagonal, simpsState]
  let P := (List.ofFn fun k : Fin N ↦ S (σ k) (σ (k + 1))).prod
  have hconj := list_prod_conj_of_symm (ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ)
    (fun k : Fin N ↦ S (σ k) (σ (k + 1)))
    (fun k : Fin N ↦ splitLegPhase g (σ k) (σ (k + 1))) (fun k ↦ hS g _ _)
  have htr : ((ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ) * P *
      (((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ)).trace =
      (∏ k : Fin N, splitLegPhase g (σ k) (σ (k + 1))) * P.trace := by
    rw [hconj, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv (ρ.X g), Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  rw [← htr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul (ρ.X g), Matrix.one_mul]

/-- Any MPS tensor `A` realizing a split-index symmetric state `simpsState S` at every positive
length is fixed by `combinedFamily`. -/
theorem fixesMPV_combinedFamily_of_eq_simpsState {D_S D_A : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω}
    (hS : IsSplitIndexSymmetric S ρ) {A : MPSTensor 2 D_A}
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N)
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    FixesMPV (combinedFamily.tensor g) A := fun N hN ↦ by
  have : NeZero N := ⟨by omega⟩
  rw [hEq N, ← mpv_simpsToMPS S N]
  exact fixesMPV_combinedFamily_of_isSplitIndexSymmetric hS g N hN

/-! ### Explicit `ActionData` for `combinedFamily` on `simpsToMPS S` -/

private def actBondEquiv (m D_S : ℕ) : Fin (m * (2 * D_S)) ≃ Fin m × (Fin 2 × Fin D_S) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv.symm)

private lemma actBondEquiv_apply {m D_S : ℕ} (l : Fin m) (a : Fin 2) (α : Fin D_S) :
    actBondEquiv m D_S (finProdFinEquiv (l, finProdFinEquiv (a, α))) = (l, (a, α)) := by
  simp [actBondEquiv]

/-- Explicit left action cap `V_g` for `combinedFamily` acting on `simpsToMPS S`: projects onto
the `0`-th MPO bond index and applies `(ρ.X g)⁻¹` on the split-index bond.
Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
def simpsActionV {D_S : ℕ} {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix (Fin (2 * D_S)) (Fin (combinedFamily.bondDim g * (2 * D_S))) ℂ :=
  (Matrix.of fun (r : Fin 2 × Fin D_S) (c : Fin (combinedFamily.bondDim g) × (Fin 2 × Fin D_S)) ↦
    if c.1.val = 0 ∧ r.1 = c.2.1 then
      (((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) r.2 c.2.2
    else 0).submatrix finProdFinEquiv.symm (actBondEquiv (combinedFamily.bondDim g) D_S)

/-- Explicit right action cap `W_g` for `combinedFamily` acting on `simpsToMPS S`: multiplies the
MPO bond index `l` and physical-memory bit `a` by `(-1)^(l * a)` and applies `ρ.X g` on the
split-index bond. Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
def simpsActionW {D_S : ℕ} {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix (Fin (combinedFamily.bondDim g * (2 * D_S))) (Fin (2 * D_S)) ℂ :=
  (Matrix.of fun (r : Fin (combinedFamily.bondDim g) × (Fin 2 × Fin D_S)) (c : Fin 2 × Fin D_S) ↦
    if r.2.1 = c.1 then
      (-1 : ℂ) ^ (r.1.val * r.2.1.val) * (ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ) r.2.2 c.2
    else 0).submatrix (actBondEquiv (combinedFamily.bondDim g) D_S) finProdFinEquiv.symm

private lemma simpsActionV_apply {D_S : ℕ} {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g : Multiplicative (ZMod 2 × ZMod 2))
    (a b : Fin 2) (α β : Fin D_S) (l : Fin (combinedFamily.bondDim g)) :
    simpsActionV ρ g (finProdFinEquiv (a, α)) (finProdFinEquiv (l, finProdFinEquiv (b, β))) =
      if l.val = 0 ∧ a = b then
        (((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) α β
      else 0 := by
  simp only [simpsActionV, Matrix.submatrix_apply, Equiv.symm_apply_apply, actBondEquiv_apply,
    Matrix.of_apply]

private lemma simpsActionW_apply {D_S : ℕ} {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g : Multiplicative (ZMod 2 × ZMod 2))
    (l : Fin (combinedFamily.bondDim g)) (a b : Fin 2) (α β : Fin D_S) :
    simpsActionW ρ g (finProdFinEquiv (l, finProdFinEquiv (a, α))) (finProdFinEquiv (b, β)) =
      if a = b then (-1 : ℂ) ^ (l.val * a.val) * (ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ) α β
      else 0 := by
  simp only [simpsActionW, Matrix.submatrix_apply, Equiv.symm_apply_apply, actBondEquiv_apply,
    Matrix.of_apply]

/-- The explicit action caps satisfy `V_g * W_g = 1` for every `g ∈ ℤ₂ × ℤ₂`. -/
theorem simpsActionV_mul_simpsActionW {D_S : ℕ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    simpsActionV ρ g * simpsActionW ρ g = 1 := by
  rw [simpsActionV, simpsActionW,
    Matrix.submatrix_mul_equiv _ _ _ (actBondEquiv (combinedFamily.bondDim g) D_S) _,
    ← Matrix.submatrix_one_equiv finProdFinEquiv.symm]
  congr 1; ext ⟨a, α⟩ ⟨c, γ⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  let l0 : Fin (combinedFamily.bondDim g) := ⟨0, combinedFamily.bondDim_pos g⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem l0 (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp only [l0, true_and, zero_mul, pow_zero, one_mul]
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte, true_and]
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Units.inv_mul (ρ.X g)) α) γ
      · simp [hac]
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb]
  · intro l _ hl
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [show l.val ≠ 0 from fun h ↦ hl (Fin.ext h)]

private def forcedBond (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin 2) :
    Fin (combinedFamily.bondDim g) :=
  ⟨if g.toAdd.2 = 0 then 0 else i.val, by
    change (if g.toAdd.2 = 0 then 0 else i.val) < czBondDim g.toAdd.2
    have hq : g.toAdd.2 = 0 ∨ g.toAdd.2 = 1 := by
      generalize (g.toAdd.2 : Fin 2) = q; fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hq with hq | hq <;> simp [hq, czBondDim, i.isLt]⟩

private theorem forcedBond_iff (g : Multiplicative (ZMod 2 × ZMod 2)) (j : Fin 2)
    (r : Fin (combinedFamily.bondDim g)) :
    (g.toAdd.2.val = 0 ∨ r.val = j.val) ↔ r = forcedBond g j := by
  by_cases h0 : g.toAdd.2 = 0
  · have hlt : r.val < 1 := by
      have h := r.isLt; change r.val < czBondDim g.toAdd.2 at h; simpa [h0, czBondDim] using h
    exact ⟨fun _ ↦ Fin.ext (by simp only [forcedBond, h0, ↓reduceIte]; omega),
      fun _ ↦ Or.inl (by simp [h0])⟩
  · have hv : g.toAdd.2.val ≠ 0 := fun h ↦ h0 (by simpa [ZMod.val_eq_zero] using h)
    exact ⟨fun h ↦ Fin.ext (by simp only [forcedBond, h0, ↓reduceIte]; exact h.resolve_left hv),
      fun h ↦ Or.inr (by simpa [forcedBond, h0] using congrArg Fin.val h)⟩

private theorem combinedLabelRational_apply (p q i j : Fin 2) (l r : Fin (czBondDim q)) :
    combinedLabelRational p q i j l r =
      if i = j ∧ (q.val = 0 ∨ r.val = j.val) then (-1 : ℚ) ^ (p.val * j.val + l.val * j.val)
      else 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases r <;>
    decide

-- Declaration-scoped transparency unfolds the pinned `ZMod 2`/`Fin 2` identification in the
-- dependent bond indices of `combinedRationalTensor` and `combinedFusionV`.
set_option backward.isDefEq.respectTransparency false in
private theorem combinedFamily_tensor_apply (g : Multiplicative (ZMod 2 × ZMod 2))
    (i j : Fin 2) (l r : Fin (combinedFamily.bondDim g)) :
    combinedFamily.tensor g (i, j) l r =
      if i = j ∧ r = forcedBond g j then
        (combinedZCharacter g j : ℂ) * (-1 : ℂ) ^ (l.val * j.val)
      else 0 := by
  rw [← complexOfRing_combinedRationalTensor g i j, Matrix.complexOfRing_apply]
  change (Rat.castHom ℂ) (combinedLabelRational g.toAdd.1 g.toAdd.2 i j l r) = _
  rw [combinedLabelRational_apply]
  have hiff : (i = j ∧ (g.toAdd.2.val = 0 ∨ r.val = j.val)) ↔ (i = j ∧ r = forcedBond g j) :=
    and_congr_right fun _ ↦ forcedBond_iff g j r
  change (Rat.castHom ℂ) (if i = j ∧ (g.toAdd.2.val = 0 ∨ r.val = j.val) then
    (-1 : ℚ) ^ (g.toAdd.1.val * j.val + l.val * j.val) else 0) = _
  rw [if_congr hiff rfl rfl]
  split_ifs
  · simp only [pow_add, map_mul, map_pow, map_neg, map_one, combinedZCharacter, MonoidHom.coe_mk,
      OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  · exact map_zero _

private theorem combinedZCharacter_mul_forcedBond_sign
    (g : Multiplicative (ZMod 2 × ZMod 2)) (a b : Fin 2) :
    (combinedZCharacter g a : ℂ) * (-1 : ℂ) ^ ((forcedBond g a).val * b.val) =
      splitLegPhase g a b := by
  rw [combinedZCharacter_val, splitLegPhase]
  by_cases hq : g.toAdd.2 = 0 <;> simp [forcedBond, hq, czSign]

private theorem actTensor_simpsToMPS_apply {D_S : ℕ}
    (S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (i a b : Fin 2) (α β : Fin D_S)
    (l r : Fin (combinedFamily.bondDim g)) :
    actTensor (combinedFamily.tensor g) (simpsToMPS S) i
        (finProdFinEquiv (l, finProdFinEquiv (a, α)))
        (finProdFinEquiv (r, finProdFinEquiv (b, β))) =
      if r = forcedBond g i ∧ a = i then
        (combinedZCharacter g i : ℂ) * (-1 : ℂ) ^ (l.val * i.val) * S i b α β
      else 0 := by
  rw [actTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.kroneckerMap_apply, combinedFamily_tensor_apply, simpsToMPS_apply]
    by_cases hr : r = forcedBond g i <;> by_cases ha : a = i <;> simp [hr, ha]
  · intro j _ hj; rw [Matrix.kroneckerMap_apply, combinedFamily_tensor_apply]; simp [Ne.symm hj]

/-- **Exact right pulling-through** of `simpsActionW ρ g` past every letter of
`actTensor (combinedFamily.tensor g) (simpsToMPS S)`.
Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem actTensor_simpsToMPS_mul_simpsActionW {D_S : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω}
    (hS : IsSplitIndexSymmetric S ρ) (g : Multiplicative (ZMod 2 × ZMod 2)) (i : Fin 2) :
    actTensor (combinedFamily.tensor g) (simpsToMPS S) i * simpsActionW ρ g =
      simpsActionW ρ g * simpsToMPS S i := by
  ext x y
  obtain ⟨⟨l, x'⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective x'
  obtain ⟨⟨c, γ⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hLHS :
      (∑ z, actTensor (combinedFamily.tensor g) (simpsToMPS S) i
          (finProdFinEquiv (l, finProdFinEquiv (a, α))) z *
        simpsActionW ρ g z (finProdFinEquiv (c, γ))) =
      if a = i then (-1 : ℂ) ^ (l.val * i.val) *
        ((splitLegPhase g i c • (S i c * (ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ))) α γ) else 0 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem (forcedBond g i) (Finset.mem_univ _)]
    · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
      · simp_rw [actTensor_simpsToMPS_apply, simpsActionW_apply]
        by_cases ha : a = i
        · simp only [ha, and_self, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
            Finset.mul_sum]
          rw [← combinedZCharacter_mul_forcedBond_sign g i c]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
        · simp [ha]
      · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [simpsActionW_apply, hb]
    · intro r _ hr; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [actTensor_simpsToMPS_apply, hr]
  have hRHS :
      (∑ z, simpsActionW ρ g (finProdFinEquiv (l, finProdFinEquiv (a, α))) z *
        simpsToMPS S i z (finProdFinEquiv (c, γ))) =
      if a = i then
        (-1 : ℂ) ^ (l.val * i.val) * (((ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ) * S i c) α γ)
      else 0 := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases ha : a = i
      · subst ha; simp only [↓reduceIte, simpsActionW_apply, simpsToMPS_apply, Matrix.mul_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp only [ha, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [simpsActionW_apply, ha]
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [simpsToMPS_apply, hb]
  rw [hLHS, hRHS, ← hS g i c]

/-- Explicit `ActionData` for `combinedFamily` on the canonical lifting `simpsToMPS S` of any
split-index symmetric tensor `S`. Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
def simpsActionData {D_S : ℕ} {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω} (hS : IsSplitIndexSymmetric S ρ) :
    ActionData combinedFamily (simpsToMPS S) where
  V g := simpsActionV ρ g
  W g := simpsActionW ρ g
  isReduction g := IsReduction.iff_forall_evalWord.mpr fun w ↦ by
    rw [Matrix.mul_assoc,
      Kraus.evalWord_intertwine _ _ _ (actTensor_simpsToMPS_mul_simpsActionW hS g),
      ← Matrix.mul_assoc, simpsActionV_mul_simpsActionW ρ g, Matrix.one_mul]

private theorem combinedFusionV_zero_apply : ∀ (q r : Fin 2)
    (l₁ : Fin (czBondDim q)) (l₂ : Fin (czBondDim r)),
    combinedFusionV q r ⟨0, by fin_cases q <;> fin_cases r <;> decide⟩
        (finProdFinEquiv (l₁, l₂)) =
      if l₁.val = 0 ∧ l₂.val = 0 then (1 : ℚ) else 0 := by
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
private theorem combinedFusionData_V_zero_apply (g h : Multiplicative (ZMod 2 × ZMod 2))
    (l₁ : Fin (combinedFamily.bondDim g)) (l₂ : Fin (combinedFamily.bondDim h)) :
    combinedFusionData.V g h ⟨0, combinedFamily.bondDim_pos (g * h)⟩
        (finProdFinEquiv (l₁, l₂)) =
      if l₁.val = 0 ∧ l₂.val = 0 then 1 else 0 := by
  change (Rat.castHom ℂ) (combinedFusionV g.toAdd.2 h.toAdd.2 ⟨0, _⟩ (finProdFinEquiv (l₁, l₂))) = _
  rw [combinedFusionV_zero_apply]; split_ifs <;> simp

private theorem projRep_inv_mul_inv {D_S : ℕ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    (ρ : ProjectiveRepresentation (D := D_S) ω) (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) *
        (((ρ.X h)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) =
      (((ω (h, g))⁻¹ : ℂˣ) : ℂ) •
        (((ρ.X (g * h))⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) := by
  have hmul : (ρ.X h : Matrix (Fin D_S) (Fin D_S) ℂ) * (ρ.X g : Matrix (Fin D_S) (Fin D_S) ℂ) =
      (ω (h, g) : ℂ) • (ρ.X (g * h) : Matrix (Fin D_S) (Fin D_S) ℂ) := by
    rw [ρ.map_mul h g, zmod2Sq_mul_comm h g]
  have hstep :
      ((((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) *
        (((ρ.X h)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ)) *
      ((ω (h, g) : ℂ) • (ρ.X (g * h) : Matrix (Fin D_S) (Fin D_S) ℂ)) = 1 := by
    rw [← hmul, Matrix.mul_assoc, ← Matrix.mul_assoc (((ρ.X h)⁻¹ : GL (Fin D_S) ℂ) :
      Matrix (Fin D_S) (Fin D_S) ℂ), Units.inv_mul (ρ.X h), Matrix.one_mul, Units.inv_mul (ρ.X g)]
  simpa only [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
    Units.mul_inv (ρ.X (g * h)), Matrix.mul_one, Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (ω (h, g)).ne_zero, one_smul] using congrArg (fun M ↦
      ((ω (h, g))⁻¹ : ℂˣ).val •
        (M * (((ρ.X (g * h))⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ))) hstep

/-- **Exact fusion-action tree identity on `simpsToMPS S`**: for every `g, h ∈ ℤ₂ × ℤ₂`, the
successive-action left boundary equals `(ω (h, g))⁻¹` times the fusion-then-action left boundary
as an exact matrix equality. Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem simpsActionData_actV_eq_smul_fuseV {D_S : ℕ}
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω}
    (hS : IsSplitIndexSymmetric S ρ) (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (simpsActionData hS).actV g h =
      (((ω (h, g))⁻¹ : ℂˣ) : ℂ) • (simpsActionData hS).fuseV combinedFusionData g h := by
  ext x y
  obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨l12, y'⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective l12
  obtain ⟨⟨b, β⟩, rfl⟩ := finProdFinEquiv.surjective y'
  have hAct :
      (simpsActionData hS).actV g h (finProdFinEquiv (a, α))
          (finProdFinEquiv (finProdFinEquiv (l₁, l₂), finProdFinEquiv (b, β))) =
        if l₁.val = 0 ∧ l₂.val = 0 ∧ a = b then
          ((((ρ.X g)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) *
            (((ρ.X h)⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ)) α β else 0 := by
    rw [ActionData.actV, mulTensorAssocInvMatrix, PEquiv.mul_toMatrix_toPEquiv]
    change (simpsActionV ρ g * idKron (combinedFamily.bondDim g) (simpsActionV ρ h))
      (finProdFinEquiv (a, α))
      (mulTensorAssocEquiv (combinedFamily.bondDim g) (combinedFamily.bondDim h) (2 * D_S)
        (finProdFinEquiv (finProdFinEquiv (l₁, l₂), finProdFinEquiv (b, β)))) = _
    rw [show mulTensorAssocEquiv (combinedFamily.bondDim g) (combinedFamily.bondDim h) (2 * D_S)
        (finProdFinEquiv (finProdFinEquiv (l₁, l₂), finProdFinEquiv (b, β))) =
        finProdFinEquiv (l₁, finProdFinEquiv (l₂, finProdFinEquiv (b, β))) by
          simp [mulTensorAssocEquiv],
      Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem l₁ (Finset.mem_univ _)]
    · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · by_cases h1 : l₁.val = 0 <;> by_cases h2 : l₂.val = 0 <;> by_cases hab : a = b
        · subst hab; simp only [h1, h2, true_and, ↓reduceIte, idKron, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
            simpsActionV_apply, Matrix.mul_apply]
        all_goals
          simp only [h1, h2, hab, and_false, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ ↦ by
            simp only [simpsActionV_apply, idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, h1, h2, hab, true_and,
              false_and, and_false, ↓reduceIte, zero_mul, mul_zero]
      · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [simpsActionV_apply]; simp only [Ne.symm hc, and_false, ↓reduceIte, zero_mul]
    · intro l _ hl; exact Finset.sum_eq_zero fun _ _ ↦ by simp [idKron, hl]
  have hFuse :
      (simpsActionData hS).fuseV combinedFusionData g h (finProdFinEquiv (a, α))
          (finProdFinEquiv (finProdFinEquiv (l₁, l₂), finProdFinEquiv (b, β))) =
        if l₁.val = 0 ∧ l₂.val = 0 ∧ a = b then
          (((ρ.X (g * h))⁻¹ : GL (Fin D_S) ℂ) : Matrix (Fin D_S) (Fin D_S) ℂ) α β else 0 := by
    rw [ActionData.fuseV, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    let l0 : Fin (combinedFamily.bondDim (g * h)) := ⟨0, combinedFamily.bondDim_pos (g * h)⟩
    rw [Finset.sum_eq_single_of_mem l0 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem (finProdFinEquiv (b, β)) (Finset.mem_univ _)]
      · rw [show (simpsActionData hS).V (g * h) = simpsActionV ρ (g * h) from rfl,
          simpsActionV_apply, kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
          combinedFusionData_V_zero_apply g h l₁ l₂]
        by_cases h1 : l₁.val = 0 <;> by_cases h2 : l₂.val = 0 <;> by_cases hab : a = b <;>
          simp only [l0, h1, h2, hab, true_and, false_and, and_false, ↓reduceIte, mul_one, mul_zero]
      · intro z _ hz; simp [kronId, hz]
    · intro l _ hl
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      obtain ⟨⟨c, γ⟩, rfl⟩ := finProdFinEquiv.surjective z
      rw [show (simpsActionData hS).V (g * h) = simpsActionV ρ (g * h) from rfl,
        simpsActionV_apply]
      simp only [show l.val ≠ 0 from fun h0 ↦ hl (Fin.ext h0), false_and, ↓reduceIte, zero_mul]
  rw [hAct, Matrix.smul_apply, smul_eq_mul, hFuse, projRep_inv_mul_inv ρ g h]
  by_cases hc : l₁.val = 0 ∧ l₂.val = 0 ∧ a = b <;> simp [hc]

/-! ### Reduction transport of `L`-symbols to any normal realization -/

/-- **General reduction transport of `L`-symbols**: if an `F`-invariant tensor `B` (not necessarily
normal) has `ActionData` whose double-action trees are dressed proportional with scalars
`lam (g, h)`, and `A` is any normal positive-dimensional MPS tensor with `SameMPV₂Pos B A`, then
the selected `L`-symbol of any `ActionData F A` differs from `lam` by a two-coboundary.
Source: Molnár–Ge–Schuch–Cirac (`arXiv:1706.07329v2`, Proposition 20 and Theorem 22);
Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos
    {G : Type} [Group G] {d D_B D_A : ℕ} {F : GroupFamily G (Fin d)} (fd : FusionData F)
    {B : MPSTensor d D_B} (adB : ActionData F B) (hinvB : ∀ g, FixesMPV (F.tensor g) B)
    {A : MPSTensor d D_A} (hA : Kraus.IsNormal A) (hDA : 0 < D_A)
    (hSame : SameMPV₂Pos B A) (adA : ActionData F A) (lam : G × G → ℂˣ)
    (hB : ∀ g h, IsDressedProportional (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adB.actV g h) (adB.fuseV fd g h) (lam (g, h) : ℂ)) :
    ∃ γ : G → ℂˣ, ∀ g h : G,
      PermutationCochains.twoCochainEquiv.symm (adA.lSymbol fd) () g h =
        γ g * γ h * (γ (g * h))⁻¹ * lam (g, h) := by
  have : NeZero D_A := ⟨hDA.ne'⟩
  obtain ⟨P, Q, hPQ⟩ := MPSTensor.exists_isReduction_of_isNormal_of_sameMPV₂Pos A B hA hSame
  have hinvA : ∀ g, FixesMPV (F.tensor g) A := fun g N hN ↦ by
    simpa only [show (fun τ : Fin N → Fin d ↦ mpv B τ) = fun τ ↦ mpv A τ from
      funext (hSame N hN)] using hinvB g N hN
  have hex (g : G) : ∃ z : ℂ, z ≠ 0 ∧
      IsDressedProportional (actTensor (F.tensor g) B)
        (adA.V g * idKron (F.bondDim g) P) (P * adB.V g) z :=
    ((hPQ.actTensor_idKron (F.tensor g)).trans (adA.isReduction g)).exists_isDressedProportional
      ((adB.isReduction g).trans hPQ) hA ((hinvA g).sameMPV₂Pos_actTensor hSame)
  choose z hz hγ using hex
  refine ⟨fun g ↦ Units.mk0 (z g) (hz g), fun g h ↦ ?_⟩
  have hActStep : IsDressedProportional (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adA.actV g h * idKron (F.bondDim g * F.bondDim h) P) (P * adB.actV g h) (z h * z g) := by
    have h1 := ((hγ h).actTensor_idKron (F.tensor g)).mul_left (adA.V g)
    have h2 := (hγ g).pullback ((adB.isReduction h).actTensor_idKron (F.tensor g))
      (((hinvB g).sameMPV₂Pos_actTensor ((hinvB h).sameMPV₂Pos_actTensor (.refl B))).trans
        ((hinvB g).sameMPV₂Pos_actTensor (.refl B)).symm)
    have h12 : IsDressedProportional (actTensor (F.tensor g) (actTensor (F.tensor h) B))
        (adA.V g * idKron (F.bondDim g) (adA.V h) * idKron (F.bondDim g) (idKron (F.bondDim h) P))
        (P * (adB.V g * idKron (F.bondDim g) (adB.V h))) (z h * z g) := by
      simp only [idKron_mul, Matrix.mul_assoc] at h1 h2 ⊢; exact h1.trans h2
    have h3 := h12.of_intertwine (mulTensorAssocMatrix_mul_invMatrix _ _ _)
      (mulTensorAssocInvMatrix_mul_matrix _ _ _)
      (actTensor_mulTensor_mul_assocMatrix (F.tensor g) (F.tensor h) B)
    simpa only [ActionData.actV, Matrix.mul_assoc,
      ← assocInv_mul_idKron (F.bondDim g) (F.bondDim h) P] using h3
  have hFuseStep : IsDressedProportional (actTensor (mulTensor (F.tensor g) (F.tensor h)) B)
      (adA.fuseV fd g h * idKron (F.bondDim g * F.bondDim h) P) (P * adB.fuseV fd g h)
      (z (g * h)) := by
    have h0 := (hγ (g * h)).pullback ((fd.isReduction g h).actTensor_kronId B)
      ((((hinvB g).mulTensor (hinvB h)).sameMPV₂Pos_actTensor (.refl B)).trans
        ((hinvB (g * h)).sameMPV₂Pos_actTensor (.refl B)).symm)
    simpa only [ActionData.fuseV, Matrix.mul_assoc, ← kronId_mul_idKron (fd.V g h) P] using h0
  have hPathA := ((adA.isDressedProportional_lSymbol (fd := fd) hA hinvA () g h).pullback
    (hPQ.actTensor_idKron (mulTensor (F.tensor g) (F.tensor h)))
    ((((hinvA g).mulTensor (hinvA h)).sameMPV₂Pos_actTensor hSame).trans
      (((hinvA g).mulTensor (hinvA h)).sameMPV₂Pos_actTensor (.refl A)).symm)).trans hFuseStep
  obtain ⟨Wact, hWact⟩ := adA.exists_isReduction_actV g h
  have hEqVal := hPathA.eq_of_forall_exists_ne_zero (hActStep.trans ((hB g h).mul_left P))
    (((hPQ.actTensor_idKron (mulTensor (F.tensor g) (F.tensor h))).trans
      hWact).exists_mul_evalWord_ne_zero hA hDA)
  apply Units.ext
  have hgh0 : z (g * h) ≠ 0 := hz (g * h)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact mul_right_cancel₀ hgh0 (by
    calc ((PermutationCochains.twoCochainEquiv.symm (adA.lSymbol fd) () g h : ℂˣ) : ℂ) * z (g * h)
        = z h * z g * (lam (g, h) : ℂ) := hEqVal
      _ = z g * z h * (z (g * h))⁻¹ * (lam (g, h) : ℂ) * z (g * h) := by field_simp)

/-- **General SIMPS-to-MPO `L`-symbol bridge**: for any split-index symmetric tensor `S` (`0 < D_S`)
with projective representation `ρ` of factor system `ω` and any normal MPS `A` (`0 < D_A`) realizing
`simpsState S` at every positive length, the reduction-independent relative `L`-symbol class of `A`
against `zeroState` under `combinedFamily` equals `[ω]` in `H²(ℤ₂ × ℤ₂, ℂˣ)`.
Source: Stephen (`arXiv:2404.15883`, Section 6.3); Franco Rubio–Bochniak–Cirac
(`arXiv:2502.20257`, line 3970). -/
theorem simps_relativeLSymbol_H2π_eq {D_S D_A : ℕ} (hDS : 0 < D_S) (hDA : 0 < D_A)
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω} (hS : IsSplitIndexSymmetric S ρ)
    {A : MPSTensor 2 D_A} (hA : Kraus.IsNormal A)
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N)
    (fd : FusionData combinedFamily) (adA : ActionData combinedFamily A)
    (bd : ActionData combinedFamily zeroState) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
          hA zeroState_isNormal hDA one_pos (fixesMPV_combinedFamily_of_eq_simpsState hS hEq)
          fixesMPV_combinedFamily_zeroState fd adA bd)) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) := by
  have hinvA := fixesMPV_combinedFamily_of_eq_simpsState hS hEq
  rw [(H2π_eq_iff_isMulCoboundary₂_div
    (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
      hA zeroState_isNormal hDA one_pos hinvA fixesMPV_combinedFamily_zeroState fd adA bd)
    (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
      hA zeroState_isNormal hDA one_pos hinvA fixesMPV_combinedFamily_zeroState
      combinedFusionData adA combinedZeroActionData)).2
    (ActionData.relative_lSymbol_isMulCoboundary₂_div combinedFamily_isNormalRepresentation
      hA zeroState_isNormal hDA one_pos hinvA fixesMPV_combinedFamily_zeroState
      combinedFusionData fd adA adA combinedZeroActionData bd),
    H2π_eq_iff_commPhase_eq]
  obtain ⟨γ, hγ⟩ := exists_lSymbol_eq_coboundary_mul_of_sameMPV₂Pos combinedFusionData
    (simpsActionData hS) (fixesMPV_combinedFamily_of_isSplitIndexSymmetric hS)
    hA hDA (sameMPV₂Pos_simpsToMPS hEq) adA (fun p ↦ (ω (p.2, p.1))⁻¹)
    (fun g h ↦ ⟨0, fun w _ ↦ by rw [simpsActionData_actV_eq_smul_fuseV hS g h, Matrix.smul_mul]⟩)
  have h0 (g h : Multiplicative (ZMod 2 × ZMod 2)) :
      PermutationCochains.twoCochainEquiv.symm
        (combinedZeroActionData.lSymbol combinedFusionData) () g h = 1 :=
    Units.ext (combinedZeroActionData_lSymbol g h)
  apply Units.ext
  simp only [ScalarCocycle.commPhase, h0, div_one, hγ, zmod2Sq_mul_comm zmod2SqGenCZ zmod2SqGenZ,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]

private theorem commPhase_div_cancel (f₁ f₂ f₀ :
    Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2) → ℂˣ) :
    ScalarCocycle.commPhase (fun p ↦ f₁ p / f₂ p) zmod2SqGenZ zmod2SqGenCZ =
      ScalarCocycle.commPhase (fun p ↦ f₁ p / f₀ p) zmod2SqGenZ zmod2SqGenCZ /
        ScalarCocycle.commPhase (fun p ↦ f₂ p / f₀ p) zmod2SqGenZ zmod2SqGenCZ := by
  apply Units.ext
  simp only [ScalarCocycle.commPhase, Units.val_mul, Units.val_div_eq_div_val,
    Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]

/-- **Two-SIMPS relative `L`-symbol characterization**: for any two split-index symmetric tensors
`S₁, S₂` (`0 < D₁, D₂`) with factor systems `ω₁, ω₂` and any normal MPS realizations `A₁, A₂`
(`0 < D_A₁, D_A₂`), the relative `L`-symbol class of `A₁` and `A₂` vanishes iff `[ω₁] = [ω₂]` in
`H²(ℤ₂ × ℤ₂, ℂˣ)`. Source: Stephen (`arXiv:2404.15883`, Section 6.3). -/
theorem simps_pair_relativeLSymbol_H2π_eq_zero_iff {D₁ D₂ D_A₁ D_A₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁} {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N], (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N)
    (fd : FusionData combinedFamily) (ad₁ : ActionData combinedFamily A₁)
    (ad₂ : ActionData combinedFamily A₂) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ActionData.relative_lSymbol_isMulCocycle₂ combinedFamily_isNormalRepresentation
          hA₁ hA₂ hDA₁ hDA₂ (fixesMPV_combinedFamily_of_eq_simpsState hS₁ hEq₁)
          (fixesMPV_combinedFamily_of_eq_simpsState hS₂ hEq₂) fd ad₁ ad₂)) = 0 ↔
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) =
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)) := by
  have h1 := simps_relativeLSymbol_H2π_eq hD₁ hDA₁ hS₁ hA₁ hEq₁ fd ad₁ combinedZeroActionData
  have h2 := simps_relativeLSymbol_H2π_eq hD₂ hDA₂ hS₂ hA₂ hEq₂ fd ad₂ combinedZeroActionData
  rw [H2π_eq_zero_iff_commPhase_eq_one, H2π_eq_iff_commPhase_eq]
  rw [H2π_eq_iff_commPhase_eq] at h1 h2
  rw [← h1, ← h2, commPhase_div_cancel
    (fun p ↦ PermutationCochains.twoCochainEquiv.symm (ad₁.lSymbol fd) () p.1 p.2)
    (fun p ↦ PermutationCochains.twoCochainEquiv.symm (ad₂.lSymbol fd) () p.1 p.2)
    (fun p ↦ PermutationCochains.twoCochainEquiv.symm
      (combinedZeroActionData.lSymbol fd) () p.1 p.2),
    div_eq_one]

/-! ### Arbitrary-SIMPS pointwise-normal bounded-bond Hamiltonian-path obstructions -/

/-- The periodic vector of `A` spans the unique least-energy eigenspace of the
translation-invariant nearest-neighbour Hamiltonian generated by `h` on every ring `N ≥ 2`. -/
abbrev IsUniqueGroundLine {d D : ℕ} (h : MPOTensor.ChainOperator d 2) (A : MPSTensor d D) :
    Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N), have : NeZero N := ⟨by omega⟩; ∃ E : ℝ,
    (E : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian ∧
    (∀ z ∈ spectrum ℂ (Interaction.translationInvariant N h).hamiltonian, E ≤ z.re) ∧
    LinearMap.ker (Matrix.toEuclideanLin
      ((Interaction.translationInvariant N h).hamiltonian - (E : ℂ) • 1)) =
      Submodule.span ℂ {(WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)).symm (mpv A)}

/-- **Arbitrary-SIMPS pointwise-normal Hamiltonian-path obstruction**: if two split-index symmetric
tensors `S₁, S₂` (`0 < D₁, D₂`) carry distinct classes `[ω₁] ≠ [ω₂]` in `H²(ℤ₂ × ℤ₂, ℂˣ)`, no
uniformly gapped `combinedFamily`-symmetric Hamiltonian path admitting a pointwise bounded-bond
normal MPS ground path (`N ≥ 2`) connects any normal MPS realizations `A₁, A₂` of `S₁` and `S₂`.
Source: `arXiv:2404.15883`, Section 6.3; `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, §4. -/
theorem not_exists_mpoPointwiseNormalMPSGroundPath_of_simps_H2π_ne
    {D₁ D₂ D_A₁ D_A₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁} {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    (hne : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) ≠
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)))
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N], (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N) :
    ¬ ∃ (h₀ h₁ : MPOTensor.ChainOperator 2 2)
        (P : MPOSymmetricGappedInteractionPath combinedFamily h₀ h₁),
      Nonempty (MPOPointwiseNormalMPSGroundPath P) ∧
      IsUniqueGroundLine h₀ A₁ ∧ IsUniqueGroundLine h₁ A₂ := by
  rintro ⟨h₀, h₁, P, ⟨Q⟩, hEnd₀, hEnd₁⟩
  have : NeZero D_A₁ := ⟨hDA₁.ne'⟩; have : NeZero D_A₂ := ⟨hDA₂.ne'⟩
  have hinv₁ := fixesMPV_combinedFamily_of_eq_simpsState hS₁ hEq₁
  have hinv₂ := fixesMPV_combinedFamily_of_eq_simpsState hS₂ hEq₂
  obtain ⟨ad₁⟩ := GroupFamily.nonempty_actionData hA₁ hDA₁ hinv₁
  obtain ⟨ad₂⟩ := GroupFamily.nonempty_actionData hA₂ hDA₂ hinv₂
  exact hne ((simps_pair_relativeLSymbol_H2π_eq_zero_iff hD₁ hD₂ hDA₁ hDA₂ hS₁ hS₂ hA₁ hA₂
    hEq₁ hEq₂ combinedFusionData ad₁ ad₂).mp
    (Q.relative_lSymbol_endpoints_H2π_eq_zero combinedFamily_isNormalRepresentation
      combinedFusionData hA₁ hA₂ hEnd₀ hEnd₁ hinv₁ ad₁ ad₂))

/-- **Blocking-invariant arbitrary-SIMPS pointwise-normal Hamiltonian-path obstruction**: for every
uniform blocking length `L > 0`, if two split-index symmetric tensors `S₁, S₂` (`0 < D₁, D₂`) carry
distinct classes `[ω₁] ≠ [ω₂]` in `H²(ℤ₂ × ℤ₂, ℂˣ)`, no uniformly gapped
`(groupFamilyBlockFin combinedFamily L)`-symmetric Hamiltonian path admitting a pointwise
bounded-bond normal MPS ground path (`N ≥ 2`) connects `tensorBlockFin A₁ L` and
`tensorBlockFin A₂ L` for any normal MPS realizations `A₁, A₂` of `S₁` and `S₂`.
Source: `arXiv:2404.15883`, Section 6.3; `arXiv:2502.20257`, line 3970; `arXiv:2203.12563`, §4. -/
theorem not_exists_mpoPointwiseNormalMPSGroundPath_blockFin_of_simps_H2π_ne
    {D₁ D₂ D_A₁ D_A₂ L : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hDA₁ : 0 < D_A₁) (hDA₂ : 0 < D_A₂) (hL : 0 < L)
    {S₁ : Fin 2 → Fin 2 → Matrix (Fin D₁) (Fin D₁) ℂ}
    {S₂ : Fin 2 → Fin 2 → Matrix (Fin D₂) (Fin D₂) ℂ}
    {ω₁ ω₂ : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ₁ : ProjectiveRepresentation (D := D₁) ω₁} {ρ₂ : ProjectiveRepresentation (D := D₂) ω₂}
    (hS₁ : IsSplitIndexSymmetric S₁ ρ₁) (hS₂ : IsSplitIndexSymmetric S₂ ρ₂)
    (hne : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ hD₁)) ≠
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep ρ₂ hD₂)))
    {A₁ : MPSTensor 2 D_A₁} {A₂ : MPSTensor 2 D_A₂}
    (hA₁ : Kraus.IsNormal A₁) (hA₂ : Kraus.IsNormal A₂)
    (hEq₁ : ∀ (N : ℕ) [NeZero N], (mpv A₁ : (Fin N → Fin 2) → ℂ) = simpsState S₁ N)
    (hEq₂ : ∀ (N : ℕ) [NeZero N], (mpv A₂ : (Fin N → Fin 2) → ℂ) = simpsState S₂ N) :
    ¬ ∃ (h₀ h₁ : MPOTensor.ChainOperator (2 ^ L) 2)
        (P : MPOSymmetricGappedInteractionPath (groupFamilyBlockFin combinedFamily L) h₀ h₁),
      Nonempty (MPOPointwiseNormalMPSGroundPath P) ∧
      IsUniqueGroundLine h₀ (tensorBlockFin A₁ L) ∧
      IsUniqueGroundLine h₁ (tensorBlockFin A₂ L) := by
  rintro ⟨h₀, h₁, P, ⟨Q⟩, hEnd₀, hEnd₁⟩
  have : NeZero D_A₁ := ⟨hDA₁.ne'⟩; have : NeZero D_A₂ := ⟨hDA₂.ne'⟩
  have hinv₁ := fixesMPV_combinedFamily_of_eq_simpsState hS₁ hEq₁
  have hinv₂ := fixesMPV_combinedFamily_of_eq_simpsState hS₂ hEq₂
  obtain ⟨ad₁⟩ := GroupFamily.nonempty_actionData hA₁ hDA₁ hinv₁
  obtain ⟨ad₂⟩ := GroupFamily.nonempty_actionData hA₂ hDA₂ hinv₂
  have hzero := Q.relative_lSymbol_endpoints_H2π_eq_zero
    (isNormalRepresentation_blockFin combinedFamily_isNormalRepresentation hL)
    (fusionDataBlockFin combinedFusionData L)
    (isNormal_tensorBlockFin hA₁ hL) (isNormal_tensorBlockFin hA₂ hL) hEnd₀ hEnd₁
    (fun g ↦ fixesMPV_blockFin (hinv₁ g) hL)
    (actionDataBlockFin ad₁ L) (actionDataBlockFin ad₂ L)
  rw [relative_lSymbol_blockFin_H2π_eq combinedFamily_isNormalRepresentation
    hA₁ hA₂ hDA₁ hDA₂ hinv₁ hinv₂ combinedFusionData ad₁ ad₂ hL
    (fusionDataBlockFin combinedFusionData L)
    (actionDataBlockFin ad₁ L) (actionDataBlockFin ad₂ L)] at hzero
  exact hne ((simps_pair_relativeLSymbol_H2π_eq_zero_iff hD₁ hD₂ hDA₁ hDA₂ hS₁ hS₂ hA₁ hA₂
    hEq₁ hEq₂ combinedFusionData ad₁ ad₂).mp hzero)

private def zeroSimpsTensor (a _ : Fin 2) : Matrix (Fin 1) (Fin 1) ℂ := if a = 0 then 1 else 0

private def trivialZMod2SqProjRep :
    ProjectiveRepresentation (D := 1) (1 : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))) where
  X _ := 1
  map_mul' _ _ := by simp

private theorem zeroSimpsTensor_isSplitIndexSymmetric :
    IsSplitIndexSymmetric zeroSimpsTensor trivialZMod2SqProjRep := fun g a b ↦ by
  by_cases ha : a = 0
  · subst ha; simp [zeroSimpsTensor, trivialZMod2SqProjRep, splitLegPhase, zSign, czSign]
  · simp [zeroSimpsTensor, ha]

private theorem mpv_zeroState_eq_simpsState_zeroSimpsTensor (N : ℕ) [NeZero N] :
    (mpv zeroState : (Fin N → Fin 2) → ℂ) = simpsState zeroSimpsTensor N := by
  funext σ; rw [mpv_zeroState, simpsState]
  have hstep (m : ℕ) (f : Fin m → Fin 2) :
      (List.ofFn fun k : Fin m ↦ (if f k = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)).prod =
        (∏ k : Fin m, if f k = 0 then (1 : ℂ) else 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih (fun k ↦ f k.succ)]
      by_cases h0 : f 0 = 0 <;> simp [h0]
  rw [show (List.ofFn fun k : Fin N ↦ zeroSimpsTensor (σ k) (σ (k + 1))).prod = _ from hstep N σ,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one]
  exact Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun _ ↦ rfl

private theorem H2π_trivialZMod2SqProjRep :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep trivialZMod2SqProjRep one_pos)) = 0 := by
  have hc0 : groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep trivialZMod2SqProjRep one_pos) = 0 := by
    ext p; rfl
  rw [hc0, map_zero]

/-- **Nontrivial-class SIMPS vs `zeroState` blocking-invariant obstruction (both directions)**:
for any split-index symmetric tensor `S` (`0 < D_S`) with `[ω] ≠ 0`, any normal MPS realization `A`
(`0 < D_A`) of `S`, and any blocking length `L > 0`, no pointwise-normal bounded-bond
`(groupFamilyBlockFin combinedFamily L)`-symmetric MPS ground path connects `tensorBlockFin A L`
and `tensorBlockFin zeroState L` in either direction. -/
theorem not_exists_mpoPointwiseNormalMPSGroundPath_blockFin_simps_zeroState_of_H2π_ne_zero
    {D_S D_A L : ℕ} (hDS : 0 < D_S) (hDA : 0 < D_A) (hL : 0 < L)
    {S : Fin 2 → Fin 2 → Matrix (Fin D_S) (Fin D_S) ℂ}
    {ω : ScalarCocycle (Multiplicative (ZMod 2 × ZMod 2))}
    {ρ : ProjectiveRepresentation (D := D_S) ω} (hS : IsSplitIndexSymmetric S ρ)
    (hne : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ hDS)) ≠ 0)
    {A : MPSTensor 2 D_A} (hA : Kraus.IsNormal A)
    (hEq : ∀ (N : ℕ) [NeZero N], (mpv A : (Fin N → Fin 2) → ℂ) = simpsState S N) :
    (¬ ∃ (h₀ h₁ : MPOTensor.ChainOperator (2 ^ L) 2)
        (P : MPOSymmetricGappedInteractionPath (groupFamilyBlockFin combinedFamily L) h₀ h₁),
      Nonempty (MPOPointwiseNormalMPSGroundPath P) ∧
      IsUniqueGroundLine h₀ (tensorBlockFin A L) ∧
      IsUniqueGroundLine h₁ (tensorBlockFin zeroState L)) ∧
    (¬ ∃ (h₀ h₁ : MPOTensor.ChainOperator (2 ^ L) 2)
        (P : MPOSymmetricGappedInteractionPath (groupFamilyBlockFin combinedFamily L) h₀ h₁),
      Nonempty (MPOPointwiseNormalMPSGroundPath P) ∧
      IsUniqueGroundLine h₀ (tensorBlockFin zeroState L) ∧
      IsUniqueGroundLine h₁ (tensorBlockFin A L)) :=
  ⟨not_exists_mpoPointwiseNormalMPSGroundPath_blockFin_of_simps_H2π_ne hDS one_pos hDA one_pos hL
      hS zeroSimpsTensor_isSplitIndexSymmetric (by rwa [H2π_trivialZMod2SqProjRep])
      hA zeroState_isNormal hEq mpv_zeroState_eq_simpsState_zeroSimpsTensor,
    not_exists_mpoPointwiseNormalMPSGroundPath_blockFin_of_simps_H2π_ne one_pos hDS one_pos hDA hL
      zeroSimpsTensor_isSplitIndexSymmetric hS (by rw [H2π_trivialZMod2SqProjRep]; exact hne.symm)
      zeroState_isNormal hA mpv_zeroState_eq_simpsState_zeroSimpsTensor hEq⟩

end ControlledZGauging
