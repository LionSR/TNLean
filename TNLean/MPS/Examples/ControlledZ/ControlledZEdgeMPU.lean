/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Product.ActionTensor
public import TNLean.MPS.Operator.Simple.CommutingForm
import TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
import TNLean.MPS.Operator.Product.PhysicalAdjoint
import TNLean.Algebra.CyclicSuccessor

/-!
# Bond-2 commuting-gate matrix product unitaries

Constructs and analyzes bond-2 commuting-gate matrix product unitaries (`edgeMPU Q₀ Q₁ Φ`) for
orthogonal projectors `Q₀ + Q₁ = 1` commuting with a unitary `Φ`, generating the periodic
circuit `∏_k (Q_{0,k} ⊗ I_{k+1} + Q_{1,k} ⊗ Φ_{k+1})`:
* `EdgeMPUData`: bundled projector-unitary data `(Q₀, Q₁, Φ)`.
* `edgeMPU`, `edgeGate2`, `edge4Op`: bond-2 MPO tensor, two-site controlled gate, and three-gate
  four-site conjugation operator.
* `mpo_edgeMPU_eq_prod_edgeGate2`, `mpo_edgeMPU_mem_unitaryGroup`,
  `mpo_edgeMPU_conj_placeAlong_two`, `mpo_edgeMPU_conj_piKronecker`: periodic gate-product
  factorization, unitarity, exact 4-site conjugation of 2-local operators, and conjugation of
  uniform on-site product unitaries.
* `exists_normal_actTensor_edgeMPU`: a normal MPS realization of positive bond dimension
  `D' ≤ 2 * D` for `actTensor (edgeMPU Q₀ Q₁ Φ) A` on any normal MPS tensor `A`, from the
  unitarity of the periodic operators of `edgeMPU`.

The three-site-blocked conjugation of 2-local translation-invariant Hamiltonians under
`edgeMPU` is in `ControlledZEdgeHamiltonianConjugation`.

## References
* Stephen, arXiv:2404.15883, §6.3 (disentangling commuting-gate MPUs for split-index MPS).
* Franco Rubio–Bochniak–Cirac, arXiv:2502.20257, line 3970.
-/

@[expose] public section

noncomputable section

open ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace ControlledZGauging

-- These simplification lemmas would search for an `IsEmpty` instance at every sum over an index
-- type of the tensors below.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero Matrix.trace_eq_zero_of_isEmpty

/-! ### Projector-unitary data, bond-2 MPO tensor, and two-site gates -/

/-- Orthogonal projector pair `Q₀ + Q₁ = 1` commuting with a unitary `Φ` on `Fin d`, specifying
the commuting-gate matrix product unitary `edgeMPU Q₀ Q₁ Φ` (`arXiv:2404.15883`, §6.3). -/
structure EdgeMPUData (d : ℕ) where
  /-- Control-zero orthogonal projector. -/
  Q₀ : Matrix (Fin d) (Fin d) ℂ
  /-- Control-one orthogonal projector. -/
  Q₁ : Matrix (Fin d) (Fin d) ℂ
  /-- Target unitary commuting with both projectors. -/
  Φ : Matrix (Fin d) (Fin d) ℂ
  /-- Resolution of the identity `Q₀ + Q₁ = 1`. -/
  hsum : Q₀ + Q₁ = 1
  /-- Idempotency of `Q₀`. -/
  hQ0 : Q₀ * Q₀ = Q₀
  /-- Idempotency of `Q₁`. -/
  hQ1 : Q₁ * Q₁ = Q₁
  /-- Orthogonality `Q₀ * Q₁ = 0`. -/
  hQ01 : Q₀ * Q₁ = 0
  /-- Orthogonality `Q₁ * Q₀ = 0`. -/
  hQ10 : Q₁ * Q₀ = 0
  /-- Hermiticity of `Q₀`. -/
  hQ0H : Q₀ᴴ = Q₀
  /-- Hermiticity of `Q₁`. -/
  hQ1H : Q₁ᴴ = Q₁
  /-- Unitarity `Φᴴ * Φ = 1`. -/
  hΦU : Φᴴ * Φ = 1
  /-- Commutation `Φ * Q₀ = Q₀ * Φ`. -/
  hC0 : Φ * Q₀ = Q₀ * Φ
  /-- Commutation `Φ * Q₁ = Q₁ * Φ`. -/
  hC1 : Φ * Q₁ = Q₁ * Φ

/-- The edge matrix with virtual labels `l` and `r`: `Φ` is inserted when `l = 1`, followed by the
projection selected by `r`. -/
def edgeMat {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (l r : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  (if l = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else Φ) * (if r = 0 then Q₀ else Q₁)

/-- Bond-2 commuting-gate matrix product unitary for orthogonal projectors `Q₀, Q₁` and a
commuting unitary `Φ`, generating `∏_k (Q_{0,k} ⊗ I_{k+1} + Q_{1,k} ⊗ Φ_{k+1})` on periodic
chains (`arXiv:2404.15883`, §6.3). -/
def edgeMPU {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) : MPOTensor d 2 :=
  fun p ↦ Matrix.of fun l r : Fin 2 ↦ edgeMat Q₀ Q₁ Φ l r p.1 p.2

/-- Entry formula for `edgeMPU Q₀ Q₁ Φ` (`arXiv:2404.15883`, §6.3). -/
theorem edgeMPU_apply {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d)
    (l r : Fin 2) : edgeMPU Q₀ Q₁ Φ (i, j) l r =
      ((if l = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else Φ) *
        (if r = 0 then Q₀ else Q₁)) i j := rfl

/-- Two-site controlled gate `Q₀ ⊗ I + Q₁ ⊗ Φ` associated with `edgeMPU Q₀ Q₁ Φ`
(`arXiv:2404.15883`, §6.3). -/
def edgeGate2 {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) : MPOTensor.ChainOperator d 2 :=
  ∑ c : Fin 2, Matrix.piKronecker fun i : Fin 2 ↦
    if i = 0 then (if c = 0 then Q₀ else Q₁) else (if c = 0 then 1 else Φ)

private lemma piKronecker_conjTranspose' {ν : Type*} [Fintype ν] {ι : ν → Type*}
    (m : (k : ν) → Matrix (ι k) (ι k) ℂ) :
    (Matrix.piKronecker m)ᴴ = Matrix.piKronecker (fun k ↦ (m k)ᴴ) := by
  ext σ τ; simp [Matrix.conjTranspose_apply, Matrix.piKronecker_apply, star_prod]

/-- The two-site controlled gate `edgeGate2` is unitary (`arXiv:2404.15883`, §6.3). -/
theorem edgeGate2_mem_unitaryGroup {d : ℕ} (ed : EdgeMPUData d) :
    edgeGate2 ed.Q₀ ed.Q₁ ed.Φ ∈ Matrix.unitaryGroup (Fin 2 → Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, edgeGate2,
    Matrix.conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, piKronecker_conjTranspose', Matrix.piKronecker_mul]
  rw [Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
  ext σ τ; simp only [Matrix.add_apply, Matrix.piKronecker_apply, Fin.prod_univ_two, Fin.isValue,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  simp only [ed.hQ0H, ed.hQ1H, Matrix.conjTranspose_one, ed.hQ0, ed.hQ1, ed.hQ01, ed.hQ10, ed.hΦU,
    Matrix.one_mul, Matrix.zero_apply, zero_mul, add_zero, zero_add, ← add_mul,
    ← Matrix.add_apply, ed.hsum, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right fun h' ↦ (h h').elim]
    by_cases h0 : σ 0 = τ 0
    · by_cases h1 : σ 1 = τ 1
      · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) h
      · simp [h1]
    · simp [h0]

private def edgeSite {d M : ℕ} [NeZero M] (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (a : Fin M)
    (c : Fin 2) : Fin M → Matrix (Fin d) (Fin d) ℂ := fun k ↦
  (if k = a + 1 then (if c = 0 then 1 else Φ) else 1) *
    (if k = a then (if c = 0 then Q₀ else Q₁) else 1)

private lemma placeAlong_edgeGate2 {d M : ℕ} [NeZero M] (h2M : 2 ≤ M)
    (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (a : Fin M) :
    placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 Q₀ Q₁ Φ) =
      ∑ c : Fin 2, Matrix.piKronecker (edgeSite Q₀ Q₁ Φ a c) := by
  have hc0 : Fin.castLE h2M (0 : Fin 2) = 0 := rfl
  have hcast : Fin.castLE h2M (1 : Fin 2) = (1 : Fin M) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < M)])
  have ha1 : a ≠ a + 1 := fun h ↦
    Fin.one_ne_zero_of_two_le h2M (add_left_cancel (a := a) (by simpa using h.symm))
  rw [edgeGate2, placeAlong_sum]; refine Finset.sum_congr rfl fun c _ ↦
    placeAlong_piKronecker (X := fun _ : Fin M ↦ Fin d) (w := ringWindow h2M a)
      (fun i : Fin 2 ↦
        if i = 0 then (if c = 0 then Q₀ else Q₁) else (if c = 0 then 1 else Φ))
      (edgeSite Q₀ Q₁ Φ a c)
      (fun u ↦ by fin_cases u <;> simp [edgeSite, ringWindow_apply, hc0, hcast, ha1, ha1.symm])
      (fun v hv ↦ by
        have h0 : v ≠ a := fun h ↦ hv 0 (by simp [ringWindow_apply, hc0, h])
        have h1 : v ≠ a + 1 := fun h ↦ hv 1 (by simp [ringWindow_apply, hcast, h])
        simp [edgeSite, h0, h1])

/-- An ordered product of finite sums is the sum over choice functions of the ordered products. -/
lemma list_prod_sum_fin {α : Type*} [Fintype α] {R : Type*} [Semiring R] :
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

private lemma list_prod_piKronecker {d M : ℕ} :
    ∀ (L : List (Fin M → Matrix (Fin d) (Fin d) ℂ)),
      (L.map Matrix.piKronecker).prod = Matrix.piKronecker (fun k ↦ (L.map (· k)).prod)
  | [] => by simp [Matrix.piKronecker_one]
  | m :: ms => by simp [list_prod_piKronecker ms, Matrix.piKronecker_mul]

private lemma commute_placeAlong_edgeGate2_gen {d M : ℕ} [NeZero M] (h2M : 2 ≤ M)
    {Q₀ Q₁ Φ₁ Φ₂ : Matrix (Fin d) (Fin d) ℂ}
    (hQ01 : Q₀ * Q₁ = 0) (hQ10 : Q₁ * Q₀ = 0)
    (hC10 : Φ₁ * Q₀ = Q₀ * Φ₁) (hC11 : Φ₁ * Q₁ = Q₁ * Φ₁)
    (hC20 : Φ₂ * Q₀ = Q₀ * Φ₂) (hC21 : Φ₂ * Q₁ = Q₁ * Φ₂)
    (hΦ12 : Φ₁ * Φ₂ = Φ₂ * Φ₁) (a b : Fin M) :
    Commute
      (placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 Q₀ Q₁ Φ₁))
      (placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M b)
        (edgeGate2 Q₀ Q₁ Φ₂)) := by
  have hcm (c₁ c₂ : Fin 2) (k : Fin M) :
      edgeSite Q₀ Q₁ Φ₁ a c₁ k * edgeSite Q₀ Q₁ Φ₂ b c₂ k =
        edgeSite Q₀ Q₁ Φ₂ b c₂ k * edgeSite Q₀ Q₁ Φ₁ a c₁ k := by
    have h4 (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℂ) (hAB : B₁ * A₂ = A₂ * B₁)
        (hAA : A₁ * A₂ = A₂ * A₁) (hBB : B₁ * B₂ = B₂ * B₁)
        (hBA : B₂ * A₁ = A₁ * B₂) :
        (A₁ * B₁) * (A₂ * B₂) = (A₂ * B₂) * (A₁ * B₁) := by
      rw [Matrix.mul_assoc A₁, ← Matrix.mul_assoc B₁, hAB, Matrix.mul_assoc A₂,
        ← Matrix.mul_assoc A₁, hAA, Matrix.mul_assoc A₂, hBB]
      rw [← Matrix.mul_assoc A₁, ← hBA]; simp only [Matrix.mul_assoc]
    refine h4 _ _ _ _ (by split_ifs <;> simp [hC20, hC21]) (by split_ifs <;> simp [hΦ12])
      (by split_ifs <;> simp [hQ01, hQ10]) (by split_ifs <;> simp [hC10, hC11])
  rw [Commute, SemiconjBy, placeAlong_edgeGate2 h2M, placeAlong_edgeGate2 h2M, Finset.sum_mul,
    Finset.sum_mul]; simp_rw [Finset.mul_sum, Matrix.piKronecker_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
    congrArg _ (funext fun k ↦ hcm c₂ c₁ k)

/-- Periodic gate-product factorization of `edgeMPU`: on every ring of length `M ≥ 2`,
`mpo (edgeMPU Q₀ Q₁ Φ) M` equals the product of the `M` commuting two-site gates
`placeAlong (ringWindow h2M a) (edgeGate2 Q₀ Q₁ Φ)` (`arXiv:2404.15883`, §6.3). -/
theorem mpo_edgeMPU_eq_prod_edgeGate2 {d M : ℕ} [NeZero M] (h2M : 2 ≤ M) (ed : EdgeMPUData d) :
    mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M = (List.ofFn fun a : Fin M ↦
      placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a)
        (edgeGate2 ed.Q₀ ed.Q₁ ed.Φ)).prod := by
  simp_rw [placeAlong_edgeGate2 h2M]; rw [list_prod_sum_fin]
  have hterm (l : Fin M → Fin 2) :
      (List.ofFn fun a : Fin M ↦
        Matrix.piKronecker (edgeSite ed.Q₀ ed.Q₁ ed.Φ a (l a))).prod =
      Matrix.piKronecker (fun k ↦ edgeMat ed.Q₀ ed.Q₁ ed.Φ (l (k - 1)) (l k)) := by
    rw [show (List.ofFn fun a : Fin M ↦
          Matrix.piKronecker (edgeSite ed.Q₀ ed.Q₁ ed.Φ a (l a))) =
        (List.ofFn fun a : Fin M ↦
          edgeSite ed.Q₀ ed.Q₁ ed.Φ a (l a)).map Matrix.piKronecker by
        rw [List.map_ofFn]; rfl, list_prod_piKronecker]; congr 1; funext k
    have ha_ne : k ≠ k - 1 := fun h ↦
      Fin.one_ne_zero_of_two_le h2M (by simpa using congrArg (fun x ↦ k - x) h.symm)
    have hsub : ∀ (L : List (Fin M)), L.Nodup →
        (L.map fun a ↦ edgeSite ed.Q₀ ed.Q₁ ed.Φ a (l a) k).prod =
          (if k - 1 ∈ L then (if l (k - 1) = 0 then 1 else ed.Φ) else 1) *
            (if k ∈ L then (if l k = 0 then ed.Q₀ else ed.Q₁) else 1) := by
      intro L; induction L with
      | nil => simp
      | cons a L ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.prod_cons, ih hnd.2]
        by_cases hak : a = k
        · have hk1 : k ≠ k + 1 := fun h ↦ ha_ne (by
            have h' := (congrArg (· - 1) h).symm; rwa [add_sub_cancel_right] at h')
          subst hak
          simp only [edgeSite, hk1, ite_false, ite_true, Matrix.one_mul, List.mem_cons, true_or,
            hnd.1, ha_ne.symm, false_or, Matrix.mul_one]
          split_ifs <;> simp [ed.hC0, ed.hC1]
        · by_cases hakm : a = k - 1
          · subst hakm
            simp only [edgeSite, sub_add_cancel, ite_true, ha_ne, ite_false, Matrix.mul_one,
              List.mem_cons, true_or, hnd.1, false_or, Matrix.one_mul]
          · have h2' : k ≠ a + 1 := fun h ↦ hakm (by rw [h, add_sub_cancel_right])
            simp [edgeSite, Ne.symm hak, h2', Ne.symm hakm, List.mem_cons]
    have hfin := hsub (List.finRange M) (List.nodup_finRange M)
    simp only [List.mem_finRange, ite_true] at hfin
    rw [List.ofFn_eq_map, List.map_map]; exact hfin
  simp_rw [hterm]; ext σ τ; rw [mpo_apply_eq_sum_cyclic, Matrix.sum_apply]
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.addRight (1 : Fin M)) (Equiv.refl (Fin 2)))
    _ _ fun l ↦ ?_).symm
  simp only [Matrix.piKronecker_apply, edgeMPU, Matrix.of_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.addRight_symm_apply]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [sub_eq_add_neg, add_assoc]

/-- The periodic operator `mpo (edgeMPU Q₀ Q₁ Φ) M` is unitary for every `M ≥ 2`
(`arXiv:2404.15883`, §6.3). -/
theorem mpo_edgeMPU_mem_unitaryGroup {d M : ℕ} [NeZero M] (h2M : 2 ≤ M) (ed : EdgeMPUData d) :
    mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M ∈ Matrix.unitaryGroup (Fin M → Fin d) ℂ := by
  rw [mpo_edgeMPU_eq_prod_edgeGate2 h2M ed]
  exact Submonoid.list_prod_mem _ fun X hX ↦ by
    rcases List.mem_ofFn.mp hX with ⟨a, rfl⟩
    exact placeAlong_mem_unitaryGroup (ringWindow h2M a) (edgeGate2_mem_unitaryGroup ed)

/-! ### Four-site conjugation of two-local operators and product unitaries -/

private lemma list_prod_perm_of_comm {α R : Type*} [Monoid R] (f : α → R)
    (hcomm : ∀ a b, Commute (f a) (f b)) {L₁ L₂ : List α} (hp : L₁.Perm L₂) :
    (L₁.map f).prod = (L₂.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y L => simp only [List.map_cons, List.prod_cons, ← mul_assoc, (hcomm y x).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two-site subwindow embedding `k ↦ (k, k + 1)` inside a four-site block (`k : Fin 3`). -/
def edgeWin4Emb (k : Fin 3) : Fin 2 ↪ Fin 4 :=
  ⟨fun i ↦ ⟨k.val + i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩

/-- Three-gate four-site unitary `U_{0,1} U_{1,2} U_{2,3}` conjugating a central two-site operator
under `edgeMPU Q₀ Q₁ Φ` (`arXiv:2404.15883`, §6.3). -/
def edge4Op {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) : MPOTensor.ChainOperator d 4 :=
  placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 0) (edgeGate2 Q₀ Q₁ Φ) *
    placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) (edgeGate2 Q₀ Q₁ Φ) *
    placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 2) (edgeGate2 Q₀ Q₁ Φ)

/-- The four-site three-gate operator `edge4Op` is unitary (`arXiv:2404.15883`, §6.3). -/
theorem edge4Op_mem_unitaryGroup {d : ℕ} (ed : EdgeMPUData d) :
    edge4Op ed.Q₀ ed.Q₁ ed.Φ ∈ Matrix.unitaryGroup (Fin 4 → Fin d) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _
    (placeAlong_mem_unitaryGroup _ (edgeGate2_mem_unitaryGroup ed))
    (placeAlong_mem_unitaryGroup _ (edgeGate2_mem_unitaryGroup ed)))
    (placeAlong_mem_unitaryGroup _ (edgeGate2_mem_unitaryGroup ed))

/-- Exact four-site conjugation of a two-local ring operator by `edgeMPU Q₀ Q₁ Φ` for `M ≥ 6`
(`arXiv:2404.15883`, §6.3). -/
theorem mpo_edgeMPU_conj_placeAlong_two {d M : ℕ} [NeZero M] (h6M : 6 ≤ M) (ed : EdgeMPUData d)
    (j : Fin M) (h : MPOTensor.ChainOperator d 2) :
    mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M *
        placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow (by omega : 2 ≤ M) (j + 1)) h *
        (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M)ᴴ =
      placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow (by omega : 4 ≤ M) j)
        (edge4Op ed.Q₀ ed.Q₁ ed.Φ *
          placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
          (edge4Op ed.Q₀ ed.Q₁ ed.Φ)ᴴ) := by
  have h2M : 2 ≤ M := by omega
  have h4M : 4 ≤ M := by omega
  let g (a : Fin M) :=
    placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 ed.Q₀ ed.Q₁ ed.Φ)
  let tri : List (Fin M) := [j, j + 1, j + 2]
  let rest : List (Fin M) := (List.finRange M).filter (fun a ↦ a ∉ tri)
  have hne (c₁ c₂ : Fin 6) (hne : c₁ ≠ c₂) :
      j + ⟨c₁.val, by omega⟩ ≠ j + ⟨c₂.val, by omega⟩ := fun e ↦
    hne (Fin.ext (by simpa using congrArg Fin.val (add_left_cancel e)))
  have h1 : (1 : Fin M) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < M)])
  have h2 : (2 : Fin M) = ⟨2, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < M)])
  have htri_nd : tri.Nodup := by
    simp only [tri, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, h1, h2]
    exact ⟨⟨by simp, by simp⟩, hne 1 2 (by decide), by simp⟩
  have hperm : (List.finRange M).Perm (tri ++ rest) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange M) (List.nodup_append.mpr
      ⟨htri_nd, (List.nodup_finRange M).filter _, fun a ha b hb h ↦ by
        subst h; simp [ha] at hb⟩)).mpr
        fun a ↦ by simp only [List.mem_finRange, List.mem_append, List.mem_filter,
          decide_eq_true_eq, true_and, true_iff]; exact em (a ∈ tri)
  have hU_split : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M =
      (g j * g (j + 1) * g (j + 2)) * (rest.map g).prod := by
    rw [mpo_edgeMPU_eq_prod_edgeGate2 h2M ed, List.ofFn_eq_map,
      list_prod_perm_of_comm g (commute_placeAlong_edgeGate2_gen h2M ed.hQ01 ed.hQ10 ed.hC0 ed.hC1
        ed.hC0 ed.hC1 rfl) hperm, List.map_append, List.prod_append]; simp [tri, Matrix.mul_assoc]
  have hR_u : (rest.map g).prod ∈ Matrix.unitaryGroup (Fin M → Fin d) ℂ :=
    Submonoid.list_prod_mem _ fun X hX ↦ by
      rcases List.mem_map.mp hX with ⟨a, -, rfl⟩
      exact placeAlong_mem_unitaryGroup _ (edgeGate2_mem_unitaryGroup ed)
  have hR_comm : Commute (rest.map g).prod
      (placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M (j + 1)) h) := by
    refine Commute.list_prod_left _ _ fun X hX ↦ ?_
    rcases List.mem_map.mp hX with ⟨a, ha, rfl⟩
    simp only [rest, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, tri,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    refine commute_placeAlong_of_disjoint (w := ringWindow h2M a)
      (w' := ringWindow h2M (j + 1)) (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_) _ _
    rcases Finset.mem_map.mp hz1 with ⟨u, -, rfl⟩
    rcases Finset.mem_map.mp hz2 with ⟨v, -, heq⟩
    have hc0 : Fin.castLE h2M (0 : Fin 2) = 0 := rfl
    have hc1 : Fin.castLE h2M (1 : Fin 2) = (1 : Fin M) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < M)])
    simp only [ringWindow_apply] at heq
    match u, v with
    | 0, 0 => exact ha.2.1 (by simpa [hc0] using heq.symm)
    | 0, 1 => exact ha.2.2 (by
        have h11 : (1 : Fin M) + 1 = 2 :=
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < M)])
        rw [hc0, add_zero, hc1] at heq; simpa [add_assoc, h11] using heq.symm)
    | 1, 0 => exact ha.1 (add_right_cancel (by rw [hc0, add_zero, hc1] at heq; exact heq.symm))
    | 1, 1 => exact ha.2.1 (add_right_cancel (by rw [hc1] at heq; exact heq.symm))
  have hwin (k : Fin 3) : (edgeWin4Emb k).trans (ringWindow h4M j) =
      ringWindow h2M (j + ⟨k.val, by omega⟩) := by
    ext i; change (j + Fin.castLE h4M ⟨k.val + i.val, by omega⟩).val = _
    simp [ringWindow_apply, Fin.val_add, Nat.add_assoc]
  have hW4 : g j * g (j + 1) * g (j + 2) =
      placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h4M j)
        (edge4Op ed.Q₀ ed.Q₁ ed.Φ) := by
    simp only [edge4Op, placeAlong_mul, placeAlong_placeAlong, hwin, g, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (⟨0, by omega⟩ : Fin M) = 0 from rfl, ← h1, ← h2, add_zero]
  have hwin1 : (edgeWin4Emb 1).trans (ringWindow h4M j) = ringWindow h2M (j + 1) := by
    simpa [← h1] using hwin 1
  rw [hU_split, Matrix.conjTranspose_mul]
  calc _ = (g j * g (j + 1) * g (j + 2)) * ((rest.map g).prod *
          placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M (j + 1)) h) *
          ((rest.map g).prod)ᴴ * (g j * g (j + 1) * g (j + 2))ᴴ := by
            simp only [Matrix.mul_assoc]
    _ = (g j * g (j + 1) * g (j + 2)) *
          placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M (j + 1)) h *
          ((rest.map g).prod * ((rest.map g).prod)ᴴ) * (g j * g (j + 1) * g (j + 2))ᴴ := by
        rw [hR_comm.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [show (rest.map g).prod * ((rest.map g).prod)ᴴ = 1 from by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hR_u,
          Matrix.mul_one, hW4, ← placeAlong_conjTranspose, ← hwin1, ← placeAlong_placeAlong,
          ← placeAlong_mul, ← placeAlong_mul]

/-- Conjugating a uniform on-site product operator `U^{⊗ M}` (`M ≥ 2`) by `edgeMPU Q₀ Q₁ Φ`
yields `mpo (edgeMPU Q₀ Q₁ Z) M * U^{⊗ M}` whenever `U` commutes with `Q₀, Q₁` and
`Φ * U = Z * U * Φ` for a commuting unitary `Z` (`arXiv:2404.15883`, §6.3). -/
theorem mpo_edgeMPU_conj_piKronecker {d M : ℕ} [NeZero M] (h2M : 2 ≤ M) (ed : EdgeMPUData d)
    {U Z : Matrix (Fin d) (Fin d) ℂ}
    (hUQ0 : U * ed.Q₀ = ed.Q₀ * U) (hUQ1 : U * ed.Q₁ = ed.Q₁ * U)
    (hZQ0 : Z * ed.Q₀ = ed.Q₀ * Z) (hZQ1 : Z * ed.Q₁ = ed.Q₁ * Z)
    (hZΦ : Z * ed.Φ = ed.Φ * Z) (hZU_unit : Zᴴ * Z = 1) (hΦU : ed.Φ * U = Z * U * ed.Φ) :
    mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M * Matrix.piKronecker (fun _ : Fin M ↦ U) *
        (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M)ᴴ =
      mpo (edgeMPU ed.Q₀ ed.Q₁ Z) M * Matrix.piKronecker (fun _ : Fin M ↦ U) := by
  let edZ : EdgeMPUData d :=
    { ed with Φ := Z, hΦU := hZU_unit, hC0 := hZQ0, hC1 := hZQ1 }
  let gΦ (a : Fin M) :=
    placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 ed.Q₀ ed.Q₁ ed.Φ)
  let gZ (a : Fin M) :=
    placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 ed.Q₀ ed.Q₁ Z)
  let Uall : Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ :=
    Matrix.piKronecker (fun _ : Fin M ↦ U)
  have hstep (a : Fin M) : gΦ a * Uall = gZ a * Uall * gΦ a := by
    have hmul : gZ a * Uall * gΦ a =
        ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, Matrix.piKronecker (fun k ↦
          edgeSite ed.Q₀ ed.Q₁ Z a c₁ k * U * edgeSite ed.Q₀ ed.Q₁ ed.Φ a c₂ k) := by
      simp only [gZ, gΦ, Uall, placeAlong_edgeGate2 h2M, Finset.sum_mul, Finset.mul_sum,
        Matrix.piKronecker_mul]
      exact Finset.sum_comm
    rw [hmul]
    simp only [gΦ, Uall, placeAlong_edgeGate2 h2M, Finset.sum_mul, Matrix.piKronecker_mul]
    rw [Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
    have hoff (c₁ c₂ : Fin 2) (hQ : (if c₁ = 0 then ed.Q₀ else ed.Q₁) *
        (if c₂ = 0 then ed.Q₀ else ed.Q₁) = 0) : Matrix.piKronecker (fun k ↦
        edgeSite ed.Q₀ ed.Q₁ Z a c₁ k * U * edgeSite ed.Q₀ ed.Q₁ ed.Φ a c₂ k) = 0 := by
      ext σ τ; rw [Matrix.piKronecker_apply]; refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      have ha1 : a ≠ a + 1 := fun h ↦
        Fin.one_ne_zero_of_two_le h2M (add_left_cancel (a := a) (by simpa using h.symm))
      have hU : U * (if c₂ = 0 then ed.Q₀ else ed.Q₁) =
          (if c₂ = 0 then ed.Q₀ else ed.Q₁) * U := by
        match c₂ with | 0 => exact hUQ0 | 1 => exact hUQ1
      have hz : edgeSite ed.Q₀ ed.Q₁ Z a c₁ a * U *
          edgeSite ed.Q₀ ed.Q₁ ed.Φ a c₂ a = 0 := by
        simp only [edgeSite, ha1, ite_false, ite_true, Matrix.one_mul]
        rw [Matrix.mul_assoc, hU, ← Matrix.mul_assoc, hQ, Matrix.zero_mul]
      simp [hz]
    rw [hoff 0 1 (by simpa using ed.hQ01), hoff 1 0 (by simpa using ed.hQ10), add_zero, zero_add]
    have hdiag (c : Fin 2) : (fun k ↦ edgeSite ed.Q₀ ed.Q₁ ed.Φ a c k * U) =
        fun k ↦ edgeSite ed.Q₀ ed.Q₁ Z a c k * U * edgeSite ed.Q₀ ed.Q₁ ed.Φ a c k := by
      funext k; have ha1 : a ≠ a + 1 := fun h ↦
        Fin.one_ne_zero_of_two_le h2M (add_left_cancel (a := a) (by simpa using h.symm))
      by_cases hka : k = a
      · subst hka; match c with
        | 0 => simp only [edgeSite, ha1, ite_false, ite_true, Matrix.one_mul]; rw [Matrix.mul_assoc,
            hUQ0, ← Matrix.mul_assoc, ed.hQ0]
        | 1 => simp only [edgeSite, ha1, ite_false, ite_true, show (1 : Fin 2) ≠ 0 by decide,
            Matrix.one_mul]; rw [Matrix.mul_assoc, hUQ1, ← Matrix.mul_assoc, ed.hQ1]
      · by_cases hka1 : k = a + 1
        · subst hka1; match c with
          | 0 => simp [edgeSite, ha1.symm]
          | 1 => simp [edgeSite, ha1.symm, hΦU]
        · simp [edgeSite, hka, hka1]
    rw [hdiag 0, hdiag 1]
  have hcomm_ZΦ (a b : Fin M) : Commute (gZ a) (gΦ b) :=
    commute_placeAlong_edgeGate2_gen h2M ed.hQ01 ed.hQ10 hZQ0 hZQ1 ed.hC0 ed.hC1 hZΦ a b
  have hlist : ∀ L : List (Fin M),
      (L.map gΦ).prod * Uall = (L.map gZ).prod * Uall * (L.map gΦ).prod := by
    intro L; induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc (gΦ a), ← Matrix.mul_assoc (gΦ a)]
      have hcm : Commute (gΦ a) (L.map gZ).prod :=
        Commute.list_prod_right _ _ fun X hX ↦ by
          rcases List.mem_map.mp hX with ⟨b, -, rfl⟩; exact (hcomm_ZΦ b a).symm
      rw [hcm.eq, Matrix.mul_assoc (L.map gZ).prod, hstep a]
      have hcm2 : Commute (gZ a) (L.map gZ).prod :=
        Commute.list_prod_right _ _ fun X hX ↦ by
          rcases List.mem_map.mp hX with ⟨b, -, rfl⟩
          exact commute_placeAlong_edgeGate2_gen h2M ed.hQ01 ed.hQ10 hZQ0 hZQ1 hZQ0 hZQ1 rfl a b
      rw [← Matrix.mul_assoc (L.map gZ).prod, ← Matrix.mul_assoc (L.map gZ).prod, ← hcm2.eq]
      simp only [Matrix.mul_assoc]
  have hU_eq : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M * Uall =
      mpo (edgeMPU ed.Q₀ ed.Q₁ Z) M * Uall * mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M := by
    rw [mpo_edgeMPU_eq_prod_edgeGate2 h2M ed, mpo_edgeMPU_eq_prod_edgeGate2 h2M edZ,
      List.ofFn_eq_map, List.ofFn_eq_map]; exact hlist (List.finRange M)
  have hu : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M *
      (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) M)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (mpo_edgeMPU_mem_unitaryGroup h2M ed)
  rw [hU_eq, Matrix.mul_assoc, hu, Matrix.mul_one]

/-! ### Normal MPS extraction after acting by `edgeMPU` -/

/-- The adjoint of `edgeMPU ed.Q₀ ed.Q₁ ed.Φ` is its inverse on every nonempty ring; on one site
the operator is `Q₀ + Φ Q₁`. -/
private lemma mpo_physicalAdjointTensor_edgeMPU_mul {d : ℕ} (ed : EdgeMPUData d) {N : ℕ}
    (hN : 0 < N) : mpo (physicalAdjointTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ)) N *
      mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N = 1 := by
  have : NeZero N := ⟨hN.ne'⟩
  rw [show mpo (physicalAdjointTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ)) N =
    (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N)ᴴ from
      Matrix.ext fun σ τ ↦ mpo_physicalAdjointTensor _ N σ τ]
  obtain rfl | h2 : N = 1 ∨ 2 ≤ N := by omega
  · have h1 : mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) 1 =
        (ed.Q₀ + ed.Φ * ed.Q₁).submatrix (· 0) (· 0) := by
      ext σ τ
      simp [mpoMatrixEntry, evalWord, edgeMPU, edgeMat, Matrix.trace, Fin.sum_univ_two]
    have hU : (ed.Q₀ + ed.Φ * ed.Q₁)ᴴ * (ed.Q₀ + ed.Φ * ed.Q₁) = 1 := by
      have h01 : ed.Q₀ * (ed.Φ * ed.Q₁) = 0 := by
        rw [← Matrix.mul_assoc, ← ed.hC0, Matrix.mul_assoc, ed.hQ01, Matrix.mul_zero]
      have h10 : (ed.Φ * ed.Q₁)ᴴ * ed.Q₀ = 0 := by
        simpa [ed.hQ0H] using congrArg Matrix.conjTranspose h01
      have h11 : (ed.Φ * ed.Q₁)ᴴ * (ed.Φ * ed.Q₁) = ed.Q₁ := by
        rw [Matrix.conjTranspose_mul, ed.hQ1H, Matrix.mul_assoc, ← Matrix.mul_assoc ed.Φᴴ, ed.hΦU,
          Matrix.one_mul, ed.hQ1]
      rw [Matrix.conjTranspose_add, ed.hQ0H, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        ed.hQ0, h01, h10, h11, add_zero, zero_add, ed.hsum]
    rw [h1, Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul_equiv _ _ _ (Equiv.funUnique (Fin 1) (Fin d)) _).trans
      (by rw [hU]; exact Matrix.submatrix_one_equiv (Equiv.funUnique (Fin 1) (Fin d)))
  · exact Matrix.mem_unitaryGroup_iff'.1 (mpo_edgeMPU_mem_unitaryGroup h2 ed)

/-- **Normal MPS realization after acting by a bond-2 commuting-gate MPU**: for any normal MPS
tensor `A` (`0 < D`) and any bond-2 commuting-gate MPU `edgeMPU ed.Q₀ ed.Q₁ ed.Φ`, there is
a normal MPS tensor `B` of positive bond dimension `D' ≤ 2 * D` generating the exact same periodic
vectors as `actTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A` at every positive ring length
(`arXiv:2404.15883`, §6.3). The periodic operators are unitary, so this is the case of `edgeMPU` in
`MPOTensor.exists_isNormal_sameMPV₂Pos_actTensor`. -/
theorem exists_normal_actTensor_edgeMPU {d D : ℕ} (hD : 0 < D) {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (ed : EdgeMPUData d) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ 2 * D) (B : MPSTensor d D'),
      Kraus.IsNormal B ∧
        ∀ N : ℕ, 0 < N → (mpv B : (Fin N → Fin d) → ℂ) =
          mpv (actTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A) := by
  obtain ⟨D', B, h0, hle, hB, h⟩ := exists_isNormal_sameMPV₂Pos_actTensor
    (fun _ hN ↦ mpo_physicalAdjointTensor_edgeMPU_mul ed hN) hA hD
  exact ⟨D', h0, hle, B, hB, fun N hN ↦ funext (h N hN)⟩

end ControlledZGauging
