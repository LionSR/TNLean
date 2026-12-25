/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.MPO.PingPongCoreMPO
import QICLean.Algebra.OperatorSchmidt.Bounds

/-!
# Full-chain ALVV16 embedding of the Ping-Pong MPO

This module provides:
* `operatorSchmidtRank_le_of_submatrix_prod` and `operatorSchmidtRank_sum_smul_le`:
  product-submatrix monotonicity and linear-combination subadditivity of operator Schmidt rank.
* `alvvCounterexampleLen`, `alvvCounterexampleWL`, `alvvCounterexampleWR`,
  `alvvCounterexamplePmid`, `alvvCounterexampleHam`: embedding of the Ping-Pong core into the
  full-chain two-window geometry of ALVV Proposition 5.7.
* `place_placeAlong_aeval` and `alvvCounterexampleHam_eq_place`: polynomial evaluation commutes
  with core placement into the full chain.
* `alvvCounterexample_valid`: every window term `WL r`, `WR r` is a two-local orthogonal
  projection (`Hermitian`, idempotent, `0 ≤ h ≤ 1`), `PL = PR = 0`, and `Pmid` is positive
  semidefinite.

## References

Supporting the `B ≥ 2` exponential refutation of ALVV, arXiv:1602.08828v2, Proposition 5.7
(`prop:Cheby-AGSP-eff`, lines 1311–1333); documented in
`docs/paper-gaps/alvv16_chebyshev_middle_bond.tex`.
-/

@[expose] public section

open ManyBody (interval mem_interval)
open Matrix
open scoped BigOperators ComplexOrder Kronecker Matrix

noncomputable section

namespace TNLean.MPS.AreaLaw

/-! ## Submatrix and linear-combination operator Schmidt rank bounds -/

/-- Restricting a bipartite matrix along product maps `(fL, fR)` on the two subsystems does not
increase operator Schmidt rank. -/
theorem operatorSchmidtRank_le_of_submatrix_prod
    {α β α' β' : Type*} [Fintype α] [Finite β] [Fintype α'] [Finite β']
    (M : Matrix (α × β) (α × β) ℂ) (M' : Matrix (α' × β') (α' × β') ℂ)
    (fL : α' → α) (fR : β' → β)
    (h : ∀ a₁ a₂ b₁ b₂,
      M' (a₁, b₁) (a₂, b₂) = M (fL a₁, fR b₁) (fL a₂, fR b₂)) :
    Matrix.operatorSchmidtRank M' ≤ Matrix.operatorSchmidtRank M := by
  have hM' : M' = M.submatrix (Prod.map fL fR) (Prod.map fL fR) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    exact h a₁ a₂ b₁ b₂
  exact hM' ▸ Matrix.operatorSchmidtRank_submatrix_prod_le M fL fL fR fR

/-- Any `N`-term complex linear combination of bipartite matrices of operator Schmidt rank at
most `D` has operator Schmidt rank at most `N * D`. -/
theorem operatorSchmidtRank_sum_smul_le
    {α β : Type*} [Fintype α] [Finite β] {N D : ℕ}
    (c : Fin N → ℂ) (X : Fin N → Matrix (α × β) (α × β) ℂ)
    (hX : ∀ r : Fin N, Matrix.operatorSchmidtRank (X r) ≤ D) :
    Matrix.operatorSchmidtRank (∑ r : Fin N, c r • X r) ≤ N * D := by
  refine (Matrix.operatorSchmidtRank_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun r _ ↦
    (Matrix.operatorSchmidtRank_smul_le (c r) (X r)).trans (hX r)

/-! ## Full-chain ALVV16 Ping-Pong Hamiltonian instance -/

/-- Total chain length `L = 4 * ell + pingPongCoreLen B k` for the ALVV16 counterexample
geometry with `a = 0`, `b = 2 * ell + pingPongCoreLen B k - 1`, and `K = [2 * ell, b + 1)`. -/
def alvvCounterexampleLen (B k ell : ℕ) : ℕ :=
  4 * ell + pingPongCoreLen B k

/-- Left-window two-local orthogonal projections: `WL (2 * ell - 1)` is `pinWindowOp` at the
left core endpoint `2 * ell` (supported on `[2 * ell - 1, 2 * ell + 1)`), and all other left
window terms are `0`. -/
def alvvCounterexampleWL {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Fin (2 * ell) →
      Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
        (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  fun r ↦
    if r.val = 2 * ell - 1 then
      ManyBody.placeAt (X := fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
        ⟨2 * ell, by dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq)
    else 0

/-- Right-window two-local orthogonal projections: `WR 0` is `pinWindowOp` at the right core
endpoint `b = 2 * ell + pingPongCoreLen B k - 1` (supported on `[b, b + 2)`), and all other
right window terms are `0`. -/
def alvvCounterexampleWR {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Fin (2 * ell) →
      Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
        (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  fun r ↦
    if r.val = 0 then
      ManyBody.placeAt (X := fun _ : Fin (alvvCounterexampleLen B k ell) ↦ Fin q)
        ⟨2 * ell + pingPongCoreLen B k - 1, by
          dsimp [alvvCounterexampleLen, pingPongCoreLen]; omega⟩
        (pinWindowOp hq)
    else 0

/-- Placed middle core operator `Pmid` on `K = [2 * ell, 2 * ell + pingPongCoreLen B k)`. -/
def alvvCounterexamplePmid {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
      (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  let L := alvvCounterexampleLen B k ell
  let b := 2 * ell + pingPongCoreLen B k - 1
  let Ksites := interval L (0 + 2 * ell) (b + 1)
  let eK := intervalShiftOrderIso (L := L) (a := 0 + 2 * ell) (b := b + 1)
    (by dsimp [b, pingPongCoreLen]; omega)
    (by dsimp [L, b, alvvCounterexampleLen, pingPongCoreLen]; omega)
  let Mcore : Matrix (Fin ((b + 1) - (0 + 2 * ell)) → Fin q)
      (Fin ((b + 1) - (0 + 2 * ell)) → Fin q) ℂ :=
    (pingPongCoreMPO hq B k).submatrix
      (fun σ i ↦ σ (Fin.cast (by dsimp [b, pingPongCoreLen]; omega) i))
      (fun σ i ↦ σ (Fin.cast (by dsimp [b, pingPongCoreLen]; omega) i))
  ManyBody.place (X := fun _ ↦ Fin q) Ksites
    (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding Mcore)

/-- Full-chain ALVV16 Hamiltonian `H = ∑ a, Sum.elim (Sum.elim WL WR) ![0, Pmid, 0] a`. -/
def alvvCounterexampleHam {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) :
    Matrix (Fin (alvvCounterexampleLen B k ell) → Fin q)
      (Fin (alvvCounterexampleLen B k ell) → Fin q) ℂ :=
  ∑ a : (Fin (2 * ell) ⊕ Fin (2 * ell)) ⊕ Fin 3,
    Sum.elim (Sum.elim (alvvCounterexampleWL hq B k ell) (alvvCounterexampleWR hq B k ell))
      ![0, alvvCounterexamplePmid hq B k ell, 0] a

/-- Polynomial evaluation commutes with placing an operator on a chain interval `Ksites`. -/
theorem place_placeAlong_aeval {L N q : ℕ} {Ksites : Finset (Fin L)}
    (eK : Fin N ≃o Ksites) (X : Matrix (Fin N → Fin q) (Fin N → Fin q) ℂ)
    (P : Polynomial ℂ) :
    Polynomial.aeval
        (ManyBody.place (X := fun _ ↦ Fin q) Ksites
          (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding X)) P =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
          (Polynomial.aeval X P)) := by
  classical
  exact Polynomial.aeval_algHom_apply
    ((ManyBody.placeHom (X := fun _ : Fin L ↦ Fin q) Ksites).toAlgHom.comp
      (ManyBody.placeAlongHom (X := fun _ : Ksites ↦ Fin q) eK.toEquiv.toEmbedding).toAlgHom) X P

/-- The increasing enumeration of an interval is unique, so a placed operator does not depend on
how the endpoints and the length of the interval are written. -/
private theorem place_placeAlong_interval_congr {L q a b a' b' n n' : ℕ} (ha : a = a')
    (hb : b = b') (hn : n = n') (e : Fin n ≃o interval L a b) (e' : Fin n' ≃o interval L a' b')
    (X : Matrix (Fin n' → Fin q) (Fin n' → Fin q) ℂ) :
    ManyBody.place (X := fun _ ↦ Fin q) (interval L a b)
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) e.toEquiv.toEmbedding
          (X.submatrix (fun σ i ↦ σ (Fin.cast hn.symm i)) fun σ i ↦ σ (Fin.cast hn.symm i))) =
      ManyBody.place (X := fun _ ↦ Fin q) (interval L a' b')
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) e'.toEquiv.toEmbedding X) := by
  subst ha hb hn
  rw [Subsingleton.elim e e']
  rfl

/-- A single-site operator of the core, placed in the chain, acts at the image site. -/
private theorem place_placeAlong_singleSite {L N q : ℕ} {Ksites : Finset (Fin L)}
    (eK : Fin N ≃o Ksites) (i : Fin N) (h : Matrix (Fin q) (Fin q) ℂ) :
    ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK.toEquiv.toEmbedding
          (singleSiteProductOp fun j ↦ if j.val = i.val then h else 1)) =
      ManyBody.placeAt (X := fun _ : Fin L ↦ Fin q) (eK i).val h := by
  rw [← ManyBody.placeAlong_subtype, ManyBody.placeAlong_placeAlong,
    ManyBody.placeAt_eq_piKronecker]
  refine ManyBody.placeAlong_piKronecker _ _ _ (fun j ↦ ?_) fun v hv ↦
    Function.update_of_ne (fun h ↦ hv i h.symm) _ _
  by_cases hj : j = i
  · subst hj
    simp
  · have hne : (eK j).val ≠ (eK i).val := fun h ↦ hj (eK.injective (Subtype.ext h))
    simp [hne, Fin.val_inj, hj]

private theorem sum_ite_val_eq {n c : ℕ} {M : Type*} [AddCommMonoid M] (hc : c < n) (x : M) :
    ∑ r : Fin n, (if r.val = c then x else 0) = x := by
  simpa [Fin.ext_iff] using Finset.sum_ite_eq' Finset.univ (⟨c, hc⟩ : Fin n) fun _ ↦ x

/-- The full-chain Hamiltonian `alvvCounterexampleHam` is the placement of `pingPongCoreHam`
on `K = [2 * ell, 2 * ell + pingPongCoreLen B k)`. -/
theorem alvvCounterexampleHam_eq_place {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ)
    (hell : 1 ≤ ell) :
    let L := alvvCounterexampleLen B k ell
    let Ksites := interval L (2 * ell) (2 * ell + pingPongCoreLen B k)
    let eK := intervalShiftOrderIso (L := L) (a := 2 * ell) (b := 2 * ell + pingPongCoreLen B k)
      (by omega) (by dsimp [L, alvvCounterexampleLen]; omega)
    let eK' : Fin (pingPongCoreLen B k) ≃o Ksites :=
      (Fin.castOrderIso (by omega)).trans eK
    alvvCounterexampleHam hq B k ell =
      ManyBody.place (X := fun _ ↦ Fin q) Ksites
        (ManyBody.placeAlong (X := fun _ ↦ Fin q) eK'.toEquiv.toEmbedding
          (pingPongCoreHam hq B k)) := by
  intro L Ksites eK eK'
  have hlen : 2 ≤ pingPongCoreLen B k := by simp only [pingPongCoreLen]; omega
  have hsum : alvvCounterexampleHam hq B k ell =
      alvvCounterexamplePmid hq B k ell +
        (∑ r : Fin (2 * ell), alvvCounterexampleWL hq B k ell r) +
        (∑ r : Fin (2 * ell), alvvCounterexampleWR hq B k ell r) := by
    simp only [alvvCounterexampleHam, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_add, add_zero]
    abel
  simp only [hsum, alvvCounterexampleWL, alvvCounterexampleWR]
  rw [sum_ite_val_eq (by omega), sum_ite_val_eq (by omega), pingPongCoreHam,
    ManyBody.placeAlong_add, ManyBody.placeAlong_add, ManyBody.place_add, ManyBody.place_add]
  congr 1
  · congr 1
    · exact place_placeAlong_interval_congr (by omega) (by omega) (by omega) _ _ _
    · exact (place_placeAlong_singleSite eK' ⟨0, by omega⟩ (pinWindowOp hq)).symm
  · refine Eq.trans ?_ (place_placeAlong_singleSite eK' ⟨pingPongCoreLen B k - 1, by omega⟩
      (pinWindowOp hq)).symm
    congr 1

/-- A window term, either `0` or a copy of the projection `pinWindowOp` at a site of `S`, is an
orthogonal projection supported on `S`. -/
private theorem windowTerm_properties {L q : ℕ} (hq : 2 ≤ q) {p : Prop} [Decidable p]
    {v : Fin L} {S : Finset (Fin L)} (hv : p → v ∈ S)
    {W : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hW : W = if p then ManyBody.placeAt (X := fun _ : Fin L ↦ Fin q) v (pinWindowOp hq) else 0) :
    ManyBody.IsSupportedOn W S ∧ W.IsHermitian ∧ W * W = W ∧ W.PosSemidef ∧
      (1 - W).PosSemidef := by
  subst hW
  obtain ⟨hherm, hidem, hpsd, hle⟩ := pinWindowOp_properties hq
  split_ifs with hp
  · refine ⟨ManyBody.supportedOperators_mono (X := fun _ : Fin L ↦ Fin q)
        (Finset.singleton_subset_iff.mpr (hv hp)) (ManyBody.placeAt_mem_supportedOperators _ _),
      ManyBody.isHermitian_placeAt hherm, by rw [← ManyBody.placeAt_mul, hidem],
      ManyBody.posSemidef_placeAt hpsd, ?_⟩
    rw [← ManyBody.placeAt_one, ← ManyBody.placeAt_sub]
    exact ManyBody.posSemidef_placeAt hle
  · exact ⟨zero_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _),
      Matrix.isHermitian_zero, by simp, Matrix.PosSemidef.zero,
      by rw [sub_zero]; exact Matrix.PosSemidef.one⟩

/-- The full-chain Ping-Pong Hamiltonian satisfies every structural hypothesis of ALVV
Proposition 5.7: two-local supports and orthogonal-projection bounds (`0 ≤ h ≤ 1`, Hermitian,
idempotent) for all window terms `WL r`, `WR r`, and positive semidefiniteness of `Pmid`. -/
theorem alvvCounterexample_valid {q : ℕ} (hq : 2 ≤ q) (B k ell : ℕ) (hell : 1 ≤ ell) :
    let L := alvvCounterexampleLen B k ell
    let b := 2 * ell + pingPongCoreLen B k - 1
    (0 + 2 * ell ≤ b ∧ b + 2 * ell ≤ L - 1) ∧
      (∀ r : Fin (2 * ell),
        ManyBody.IsSupportedOn (alvvCounterexampleWL hq B k ell r)
          (interval L (0 + r.val) (0 + r.val + 2))) ∧
      (∀ r : Fin (2 * ell),
        ManyBody.IsSupportedOn (alvvCounterexampleWR hq B k ell r)
          (interval L (b + r.val) (b + r.val + 2))) ∧
      (∀ r : Fin (2 * ell),
        (alvvCounterexampleWL hq B k ell r).IsHermitian ∧
        alvvCounterexampleWL hq B k ell r * alvvCounterexampleWL hq B k ell r =
          alvvCounterexampleWL hq B k ell r ∧
        (alvvCounterexampleWL hq B k ell r).PosSemidef ∧
        (1 - alvvCounterexampleWL hq B k ell r).PosSemidef) ∧
      (∀ r : Fin (2 * ell),
        (alvvCounterexampleWR hq B k ell r).IsHermitian ∧
        alvvCounterexampleWR hq B k ell r * alvvCounterexampleWR hq B k ell r =
          alvvCounterexampleWR hq B k ell r ∧
        (alvvCounterexampleWR hq B k ell r).PosSemidef ∧
        (1 - alvvCounterexampleWR hq B k ell r).PosSemidef) ∧
      (alvvCounterexamplePmid hq B k ell).PosSemidef := by
  intro L b
  have hWL (r : Fin (2 * ell)) := windowTerm_properties hq (p := r.val = 2 * ell - 1)
    (S := interval L (0 + r.val) (0 + r.val + 2))
    (fun _ ↦ mem_interval.mpr (by dsimp; omega)) (W := alvvCounterexampleWL hq B k ell r) rfl
  have hWR (r : Fin (2 * ell)) := windowTerm_properties hq (p := r.val = 0)
    (S := interval L (b + r.val) (b + r.val + 2))
    (fun _ ↦ mem_interval.mpr (by dsimp [b]; omega)) (W := alvvCounterexampleWR hq B k ell r) rfl
  refine ⟨⟨by dsimp [b, pingPongCoreLen]; omega,
      by dsimp [L, b, alvvCounterexampleLen, pingPongCoreLen]; omega⟩,
    fun r ↦ (hWL r).1, fun r ↦ (hWR r).1, fun r ↦ (hWL r).2, fun r ↦ (hWR r).2, ?_⟩
  unfold alvvCounterexamplePmid
  exact ManyBody.posSemidef_place (ManyBody.posSemidef_placeAlong _
    ((pingPongCoreMPO_posSemidef hq B k).submatrix _))

end TNLean.MPS.AreaLaw

end
