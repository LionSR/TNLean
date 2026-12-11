/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Models
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum
import TNLean.MPS.Symmetry.MPOSymmetry.Anomaly.LSymbolBlocking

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
* `edgeConj3`, `edgeConj3_isHermitian`, `norm_edgeConj3_le`, `continuous_edgeConj3`,
  `hamiltonian_edgeConj3`: three-site-blocked nearest-neighbour conjugation of 2-local
  translation-invariant Hamiltonians under `edgeMPU`.
* `exists_normal_actTensor_edgeMPU`: rank-one subspace compression extracting a normal MPS
  realization of positive bond dimension `D' ≤ 2 * D` for `actTensor (edgeMPU Q₀ Q₁ Φ) A` on
  any normal MPS tensor `A`.

## References
* Stephen, arXiv:2404.15883, §6.3 (disentangling commuting-gate MPUs for split-index MPS).
* Franco Rubio–Bochniak–Cirac, arXiv:2502.20257, line 3970.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPSTensor MPTensor TNLean.MPS.LSymbolBlocking
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

namespace ControlledZGauging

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

private def edgeMat {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (l r : Fin 2) :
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

private lemma fin_one_ne_zero {M : ℕ} [NeZero M] (h2M : 2 ≤ M) :
    (1 : Fin M) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < M)] at hv

private lemma placeAlong_edgeGate2 {d M : ℕ} [NeZero M] (h2M : 2 ≤ M)
    (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) (a : Fin M) :
    placeAlong (X := fun _ : Fin M ↦ Fin d) (ringWindow h2M a) (edgeGate2 Q₀ Q₁ Φ) =
      ∑ c : Fin 2, Matrix.piKronecker (edgeSite Q₀ Q₁ Φ a c) := by
  have hc0 : Fin.castLE h2M (0 : Fin 2) = 0 := rfl
  have hcast : Fin.castLE h2M (1 : Fin 2) = (1 : Fin M) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < M)])
  have ha1 : a ≠ a + 1 := fun h ↦
    fin_one_ne_zero h2M (add_left_cancel (a := a) (by simpa using h.symm))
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

private lemma list_prod_sum_fin' {α : Type*} [Fintype α] {R : Type*} [Semiring R] :
    ∀ {L : ℕ} (F : Fin L → α → R),
      (List.ofFn fun r ↦ ∑ a : α, F r a).prod =
        ∑ u : Fin L → α, (List.ofFn fun r ↦ F r (u r)).prod
  | 0, _ => by simp [List.ofFn_zero]
  | L + 1, F => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_sum_fin' (fun r ↦ F r.succ), Finset.sum_mul,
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
  simp_rw [placeAlong_edgeGate2 h2M]; rw [list_prod_sum_fin']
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
      fin_one_ne_zero h2M (by simpa using congrArg (fun x ↦ k - x) h.symm)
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
        fin_one_ne_zero h2M (add_left_cancel (a := a) (by simpa using h.symm))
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
        fin_one_ne_zero h2M (add_left_cancel (a := a) (by simpa using h.symm))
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

private lemma exists_proj_factor {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    ∃ (r : ℕ) (U : Matrix (Fin n) (Fin r) ℂ) (S : Matrix (Fin r) (Fin n) ℂ),
      r ≤ n ∧ S * U = 1 ∧ (∀ x : Fin r → ℂ, U *ᵥ x ∈ V) ∧
        ∀ v ∈ V, (U * S) *ᵥ v = v := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let f : (Fin n → ℂ) →ₗ[ℂ] V := V.projectionOnto W hW
  let b := Module.finBasis ℂ V
  let U := LinearMap.toMatrix' (V.subtype.comp b.equivFun.symm.toLinearMap)
  let S := LinearMap.toMatrix' (b.equivFun.toLinearMap.comp f)
  refine ⟨Module.finrank ℂ V, U, S, (Submodule.finrank_le V).trans_eq (by simp), ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective; ext x
    simp [U, S, f, Submodule.projectionOnto_apply_left, Pi.single_apply, eq_comm]
  · intro x; rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    exact (b.equivFun.symm x).property
  · intro v hv; rw [← Matrix.mulVecLin_apply, Matrix.mulVecLin_mul, LinearMap.comp_apply,
      LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix']
    simp [f, Submodule.projectionOnto_apply_left hW ⟨v, hv⟩]

private lemma rotatePhysical_mul {d D₁ D₂ : ℕ} (M N : Matrix (Fin d) (Fin d) ℂ)
    (A : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ) :
    (fun i ↦ ∑ j, M i j • ∑ k, N j k • A k) = fun i ↦ ∑ k, (M * N) i k • A k := by
  funext i; simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

private lemma vecMulVec_mulVec_tr {m n k p : ℕ} (L : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin k) (Fin p) ℂ) (x : Fin n → ℂ) (y : Fin k → ℂ) :
    Matrix.vecMulVec (L *ᵥ x) (Rᵀ *ᵥ y) = L * Matrix.vecMulVec x y * R := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma edgeMPU_peel {d D₁ D₂ : ℕ} (ed : EdgeMPUData d)
    (A : Fin d → Matrix (Fin D₁) (Fin D₁) ℂ)
    (X : Fin d → Matrix (Fin D₁) (Fin D₂) ℂ) (l : Fin 2) (i₀ j : Fin d) :
    (∑ a, ∑ b, (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b +
        ed.Q₁ i₀ a * ed.Φᴴ j b) •
      ∑ m : Fin 2, (∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
        (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k)) =
      (∑ k, (if l = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) i₀ k • A k) *
        X j := by
  have hQ (a b : Fin 2) : (if a = 0 then ed.Q₀ else ed.Q₁) * edgeMat ed.Q₀ ed.Q₁ ed.Φ l b =
      if a = b then edgeMat ed.Q₀ ed.Q₁ ed.Φ l b else 0 := by
    match l, a, b with
    | 0, 0, 0 => simp [edgeMat, ed.hQ0]
    | 0, 0, 1 => simp [edgeMat, ed.hQ01]
    | 0, 1, 0 => simp [edgeMat, ed.hQ10]
    | 0, 1, 1 => simp [edgeMat, ed.hQ1]
    | 1, 0, 0 => simp only [edgeMat, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        ite_true]; rw [← Matrix.mul_assoc, ← ed.hC0, Matrix.mul_assoc, ed.hQ0]
    | 1, 0, 1 =>
      simp only [edgeMat, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide,
        show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true]
      rw [← Matrix.mul_assoc, ← ed.hC0, Matrix.mul_assoc, ed.hQ01, Matrix.mul_zero]
    | 1, 1, 0 => simp only [edgeMat, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        ite_true]; rw [← Matrix.mul_assoc, ← ed.hC1, Matrix.mul_assoc, ed.hQ10, Matrix.mul_zero]
    | 1, 1, 1 => simp only [edgeMat, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        ite_true]; rw [← Matrix.mul_assoc, ← ed.hC1, Matrix.mul_assoc, ed.hQ1]
  have hm (m : Fin 2) : (∑ a, ∑ b, (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b +
        ed.Q₁ i₀ a * ed.Φᴴ j b) • ((∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k))) =
      (∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m i₀ k • A k) * X j := by
    have hsp (a b) :
        (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b + ed.Q₁ i₀ a * ed.Φᴴ j b) •
          ((∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
            (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k)) =
        (ed.Q₀ i₀ a • ∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          ((1 : Matrix (Fin d) (Fin d) ℂ) j b •
            ∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k) +
        (ed.Q₁ i₀ a • ∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          (ed.Φᴴ j b •
            ∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k) := by
      simp [add_smul, smul_smul, mul_comm]
    simp_rw [hsp, Finset.sum_add_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [congrFun (rotatePhysical_mul ed.Q₀ _ A) i₀,
      congrFun (rotatePhysical_mul ed.Q₁ _ A) i₀,
      congrFun (rotatePhysical_mul 1 _ X) j, congrFun (rotatePhysical_mul ed.Φᴴ _ X) j,
      Matrix.one_mul]
    match m with
    | 0 =>
      have h0 := hQ 0 0; have h1 := hQ 1 0
      simp only [Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0 h1
      rw [h0, h1]; simp [Matrix.one_apply]
    | 1 =>
      have h0 := hQ 0 1; have h1 := hQ 1 1
      simp only [Fin.isValue, ite_true, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ite_false] at h0 h1
      rw [h0, h1]; simp [ed.hΦU, Matrix.one_apply]
  have hswap : (∑ a, ∑ b, (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b +
        ed.Q₁ i₀ a * ed.Φᴴ j b) •
        ∑ m : Fin 2, (∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k)) =
      ∑ m : Fin 2, ∑ a, ∑ b, (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b +
        ed.Q₁ i₀ a * ed.Φᴴ j b) •
        ((∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k)) := by
    simp_rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hswap, Fin.sum_univ_two, hm 0, hm 1, ← Matrix.add_mul]; congr 1
  simp only [edgeMat, ← Finset.sum_add_distrib, ← add_smul, ← Matrix.add_apply,
    ← Matrix.mul_add, ite_true, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    ed.hsum, Matrix.mul_one]

/-- Outer products of vectors in the column spaces of the maps `CL i` and of the transposes
`(CR i)ᵀ` lie in the length-`L + 2` word span of `C`, once every sandwich `CL i₀ A^w CR i₁` lies in
the word span of `C` of length `|w| + 2` and the words of length `L` of `A` span all matrices. -/
private lemma vecMulVec_mem_wordSpan_of_sandwich {d D D₂ L : ℕ} {A : MPSTensor d D}
    {C : MPSTensor d D₂} (CL : Fin d → Matrix (Fin D₂) (Fin D) ℂ)
    (CR : Fin d → Matrix (Fin D) (Fin D₂) ℂ) (hAinj : Kraus.IsNBlkInjective A L)
    (hmem_span : ∀ (w : List (Fin d)) (i₀ i₁ : Fin d),
      CL i₀ * Kraus.evalWord A w * CR i₁ ∈ Kraus.wordSpan C (w.length + 2)) :
    ∀ u ∈ ⨆ i : Fin d, LinearMap.range (Matrix.toLin' (CL i)),
      ∀ v ∈ ⨆ i : Fin d, LinearMap.range (Matrix.toLin' (CR i)ᵀ),
        Matrix.vecMulVec u v ∈ Kraus.wordSpan C (L + 2) := by
  have hgen (i₀ i₁ : Fin d) (x y : Fin D → ℂ) :
      Matrix.vecMulVec (CL i₀ *ᵥ x) ((CR i₁)ᵀ *ᵥ y) ∈ Kraus.wordSpan C (L + 2) := by
    rw [vecMulVec_mulVec_tr]
    have hwrap : ∀ M ∈ Kraus.wordSpan A L,
        CL i₀ * M * CR i₁ ∈ Kraus.wordSpan C (L + 2) :=
      fun M hM ↦ by
        induction hM using Submodule.span_induction with
        | mem _ hX => rcases hX with ⟨s, rfl⟩; simpa using hmem_span (List.ofFn s) i₀ i₁
        | zero => simp
        | add _ _ _ _ hx hy =>
          rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
        | smul _ _ _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
    exact hwrap _ (by rw [hAinj]; trivial)
  intro u hu v hv; induction hu using Submodule.iSup_induction' with
  | mem i₀ _ hw =>
    rcases hw with ⟨x, rfl⟩; induction hv using Submodule.iSup_induction' with
    | mem i₁ _ hz => rcases hz with ⟨y, rfl⟩; exact hgen i₀ i₁ x y
    | zero => rw [show Matrix.vecMulVec _ (0 : Fin D₂ → ℂ) = 0 by ext; simp]; exact
        Submodule.zero_mem _
    | add z₁ z₂ _ _ h1 h2 =>
      rw [show Matrix.vecMulVec ((Matrix.toLin' (CL i₀)) x) (z₁ + z₂) =
        Matrix.vecMulVec ((Matrix.toLin' (CL i₀)) x) z₁ +
        Matrix.vecMulVec ((Matrix.toLin' (CL i₀)) x) z₂ by ext; simp [Matrix.vecMulVec_apply,
          mul_add]]
      exact Submodule.add_mem _ h1 h2
  | zero => rw [show Matrix.vecMulVec (0 : Fin D₂ → ℂ) v = 0 by ext; simp]; exact
      Submodule.zero_mem _
  | add w₁ w₂ _ _ h1 h2 =>
    rw [show Matrix.vecMulVec (w₁ + w₂) v =
        Matrix.vecMulVec w₁ v + Matrix.vecMulVec w₂ v by
      ext; simp [Matrix.vecMulVec_apply, add_mul]]
    exact Submodule.add_mem _ h1 h2

/-- A tensor of positive bond dimension whose two-site blocking has length-`L` words spanning all
matrices has a nonzero periodic vector on `2 L` sites. -/
private lemma mpv_ne_zero_of_block_two {d D L₂ : ℕ} (hD : 0 < D) {A : MPSTensor d D}
    (hAinj2 : Kraus.IsNBlkInjective (Kraus.block A 2) L₂) :
    (mpv A : (Fin (L₂ * 2) → Fin d) → ℂ) ≠ 0 := fun hz ↦ by
  have htr0 : ∀ M ∈ Kraus.wordSpan (Kraus.block A 2) L₂, M.trace = 0 := by
    intro M hM; induction hM using Submodule.span_induction with
    | mem _ hX =>
      rcases hX with ⟨s, rfl⟩
      have hpt := congrFun hz (Kraus.blockConfigEquiv (Fin d) L₂ 2 s)
      rw [← MPSTensor.mpv_block_eq_mpv_blockConfig] at hpt; simpa [mpv_eq, coeff_eq] using hpt
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.trace_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [Matrix.trace_smul, hx, smul_zero]
  have h1 : (1 : Matrix (Fin D) (Fin D) ℂ).trace = 0 := htr0 1 (by rw [hAinj2]; trivial)
  simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_eq_zero] at h1; omega

/-- **Normal MPS realization after acting by a bond-2 commuting-gate MPU**: for any normal MPS
tensor `A` (`0 < D`) and any bond-2 commuting-gate MPU `edgeMPU ed.Q₀ ed.Q₁ ed.Φ`, rank-one
subspace compression extracts a normal MPS tensor `B` of positive bond dimension `D' ≤ 2 * D`
generating the exact same periodic vectors as `actTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A` at every
positive ring length (`arXiv:2404.15883`, §6.3). -/
theorem exists_normal_actTensor_edgeMPU {d D : ℕ} (hD : 0 < D) {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (ed : EdgeMPUData d) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ 2 * D) (B : MPSTensor d D'),
      Kraus.IsNormal B ∧
        ∀ N : ℕ, 0 < N → (mpv B : (Fin N → Fin d) → ℂ) =
          mpv (actTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A) := by
  classical
  let C : MPSTensor d (2 * D) := actTensor (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A
  let CL : Fin d → Matrix (Fin (2 * D)) (Fin D) ℂ := fun i ↦ Matrix.of fun x β ↦
    rotatePhysical (if (finProdFinEquiv.symm x).1 = 0 then 1 else ed.Φ) A i
      (finProdFinEquiv.symm x).2 β
  let CR : Fin d → Matrix (Fin D) (Fin (2 * D)) ℂ := fun i ↦ Matrix.of fun α y ↦
    rotatePhysical (if (finProdFinEquiv.symm y).1 = 0 then ed.Q₀ else ed.Q₁) A i α
      (finProdFinEquiv.symm y).2
  have hC_e (i : Fin d) (l r : Fin 2) (α β : Fin D) :
      C i (finProdFinEquiv (l, α)) (finProdFinEquiv (r, β)) =
        rotatePhysical (edgeMat ed.Q₀ ed.Q₁ ed.Φ l r) A i α β := by
    simp [C, actTensor_apply, edgeMPU, rotatePhysical_apply, Matrix.sum_apply]
  let VL : Submodule ℂ (Fin (2 * D) → ℂ) :=
    ⨆ i : Fin d, LinearMap.range (Matrix.toLin' (CL i))
  let VR : Submodule ℂ (Fin (2 * D) → ℂ) :=
    ⨆ i : Fin d, LinearMap.range (Matrix.toLin' (CR i)ᵀ)
  obtain ⟨_, UL, SL, _, hSLU, hUL_mem, hPL_fix⟩ := exists_proj_factor VL
  obtain ⟨_, UR, SR, _, hSRU, hUR_mem, hPR_fix⟩ := exists_proj_factor VR
  let PL := UL * SL; let PR := (UR * SR)ᵀ
  have hPL_C (i : Fin d) : PL * C i = C i := by
    ext x y; obtain ⟨⟨r, β⟩, rfl⟩ := finProdFinEquiv.surjective y
    have hmem : (fun x' ↦ C i x' (finProdFinEquiv (r, β))) ∈ VL := by
      rw [show (fun x' ↦ C i x' (finProdFinEquiv (r, β))) =
          ∑ k, (if r = 0 then ed.Q₀ else ed.Q₁) i k • (CL k *ᵥ Pi.single β 1) from
        funext fun x' ↦ by
        obtain ⟨⟨l, α⟩, rfl⟩ := finProdFinEquiv.surjective x'
        have hcm : edgeMat ed.Q₀ ed.Q₁ ed.Φ l r =
            (if r = 0 then ed.Q₀ else ed.Q₁) * (if l = 0 then 1 else ed.Φ) := by
          fin_cases l <;> fin_cases r <;> simp [edgeMat, ed.hC0, ed.hC1]
        rw [hC_e, hcm, rotatePhysical_apply, ← congrFun (rotatePhysical_mul _ _ A) i]
        simp [Matrix.sum_apply, Finset.sum_apply, Matrix.mulVec_single, CL, rotatePhysical_apply,
          Function.swap]]
      exact Submodule.sum_mem VL fun k _ ↦
        VL.smul_mem _ (Submodule.mem_iSup_of_mem k ⟨Pi.single β 1, rfl⟩)
    simpa [PL, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hPL_fix _ hmem) x
  have hC_PR (i : Fin d) : C i * PR = C i := by
    suffices h : (UR * SR) * (C i)ᵀ = (C i)ᵀ by simpa [PR] using congrArg Matrix.transpose h
    ext y x; obtain ⟨⟨l, α⟩, rfl⟩ := finProdFinEquiv.surjective x
    have hmem : (fun y' ↦ (C i)ᵀ y' (finProdFinEquiv (l, α))) ∈ VR := by
      rw [show (fun y' ↦ (C i)ᵀ y' (finProdFinEquiv (l, α))) =
          ∑ k, (if l = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) i k •
            ((CR k)ᵀ *ᵥ Pi.single α 1) from funext fun y' ↦ by
        obtain ⟨⟨r, β⟩, rfl⟩ := finProdFinEquiv.surjective y'
        rw [Matrix.transpose_apply, hC_e, edgeMat, rotatePhysical_apply,
          ← congrFun (rotatePhysical_mul _ _ A) i]
        simp [Matrix.sum_apply, Finset.sum_apply, Matrix.mulVec_single, CR, rotatePhysical_apply,
          Function.swap]]
      exact Submodule.sum_mem VR fun k _ ↦
        VR.smul_mem _ (Submodule.mem_iSup_of_mem k ⟨Pi.single α 1, rfl⟩)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hPR_fix _ hmem) y
  obtain ⟨r, R, S, hr_le, hSR, hR_mem, hR_fix⟩ :=
    exists_proj_factor (LinearMap.range (Matrix.toLin' (PR * PL)))
  let Lmat := S * (PR * PL)
  have hRL : R * Lmat = PR * PL := Matrix.toLin'.injective <| LinearMap.ext fun v ↦ by
    change (R * (S * (PR * PL))) *ᵥ v = (PR * PL) *ᵥ v
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; exact hR_fix _ ⟨v, rfl⟩
  let B : MPSTensor d r := fun i ↦ Lmat * C i * R
  have hevalB (w : List (Fin d)) (hw : 0 < w.length) :
      Kraus.evalWord B w = Lmat * Kraus.evalWord C w * R := by
    induction w with
    | nil => simp at hw
    | cons i w ih =>
      cases w with
      | nil => simp [B]
      | cons j w' =>
        rw [Kraus.evalWord_cons, ih (by simp), Kraus.evalWord_cons]
        calc (Lmat * C i * R) * (Lmat * Kraus.evalWord C (j :: w') * R)
            = Lmat * (C i * (R * Lmat) * (C j * Kraus.evalWord C w')) * R := by
              simp only [Kraus.evalWord_cons, Matrix.mul_assoc]
          _ = Lmat * (C i * (C j * Kraus.evalWord C w')) * R := by
              rw [hRL, ← Matrix.mul_assoc (C i), hC_PR, Matrix.mul_assoc (C i),
                ← Matrix.mul_assoc PL, hPL_C]
  have hmpvB (N : ℕ) (hN : 0 < N) : (mpv B : (Fin N → Fin d) → ℂ) = mpv C := by
    funext σ; rw [mpv_eq, coeff_eq, mpv_eq, coeff_eq, hevalB _ (by simpa),
      Matrix.trace_mul_comm _ R, ← Matrix.mul_assoc, hRL]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hCh : PL * Kraus.evalWord C (List.ofFn σ) = Kraus.evalWord C (List.ofFn σ) := by
      rw [List.ofFn_succ, Kraus.evalWord_cons, ← Matrix.mul_assoc, hPL_C]
    have hCt : Kraus.evalWord C (List.ofFn σ) * PR = Kraus.evalWord C (List.ofFn σ) := by
      rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_cons,
        Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc, hC_PR]
    rw [Matrix.mul_assoc, hCh, Matrix.trace_mul_comm, hCt]
  have hpeel_lift {M : ℕ} (X : Fin d → Matrix (Fin D) (Fin M) ℂ)
      (Y : Fin d → Matrix (Fin (2 * D)) (Fin M) ℂ)
      (hY : ∀ b m α y, Y b (finProdFinEquiv (m, α)) y =
        (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k) α y)
      (i₀ j : Fin d) : CL i₀ * X j = ∑ a, ∑ b,
        (ed.Q₀ i₀ a * (1 : Matrix (Fin d) (Fin d) ℂ) j b + ed.Q₁ i₀ a * ed.Φᴴ j b) •
          (C a * Y b) := by
    ext x y; obtain ⟨⟨l, α⟩, rfl⟩ := finProdFinEquiv.surjective x
    have hCp (a b : Fin d) : (C a * Y b) (finProdFinEquiv (l, α)) y =
        (∑ m : Fin 2, (∑ k, edgeMat ed.Q₀ ed.Q₁ ed.Φ l m a k • A k) *
          (∑ k, (if m = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) b k • X k))
          α y := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [hC_e, hY]; rfl
    have hpeel := congrFun (congrFun (edgeMPU_peel ed A X l i₀ j) α) y
    rw [Matrix.sum_apply]; simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hCp]
    rw [show (CL i₀ * X j) (finProdFinEquiv (l, α)) y =
      ((∑ k, (if l = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else ed.Φ) i₀ k • A k) *
        X j) α y by
        simp [Matrix.mul_apply, CL, rotatePhysical_apply], ← hpeel, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [Matrix.smul_apply, smul_eq_mul]
  have hW2_base := hpeel_lift CR C fun b m α y ↦ by
    obtain ⟨⟨r, β⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [hC_e, edgeMat, rotatePhysical_apply, ← congrFun (rotatePhysical_mul _ _ A) b]
    simp [Matrix.sum_apply, CR, rotatePhysical_apply]
  have hW2_step := hpeel_lift A CL fun b m α β ↦ by simp [CL, rotatePhysical_apply]
  have hmem_span : ∀ (w : List (Fin d)) (i₀ i₁ : Fin d),
      CL i₀ * Kraus.evalWord A w * CR i₁ ∈ Kraus.wordSpan C (w.length + 2) := by
    intro w; induction w with
    | nil =>
      intro i₀ i₁; rw [Kraus.evalWord_nil, Matrix.mul_one, hW2_base]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
        (by simpa [Kraus.evalWord_cons] using Kraus.evalWord_mem_wordSpan C [a, b])
    | cons j w ih =>
      intro i₀ i₁; rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, hW2_step, Matrix.sum_mul,
        Matrix.sum_mul]
      refine Submodule.sum_mem _ fun a _ ↦ ?_; rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (C a), Matrix.mul_assoc (C a)]
      refine Submodule.smul_mem _ _ ?_
      have hmulC : ∀ M ∈ Kraus.wordSpan C (w.length + 2),
          C a * M ∈ Kraus.wordSpan C (w.length + 1 + 2) := fun M hM ↦ by
        induction hM using Submodule.span_induction with
        | mem _ hX => rcases hX with ⟨s, rfl⟩; simpa [Kraus.evalWord_cons] using
            Kraus.evalWord_mem_wordSpan C (a :: List.ofFn s)
        | zero => simp
        | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
        | smul _ _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
      exact hmulC _ (ih b i₁)
  have hLA_ex := hA
  obtain ⟨LA, hLA, hAinj⟩ := hA
  have hC_outer := vecMulVec_mem_wordSpan_of_sandwich CL CR hAinj hmem_span
  have hBnorm : Kraus.IsNormal B := by
    refine ⟨LA + 2, by omega, Submodule.eq_top_of_forall_single_mem _ fun a b ↦ ?_⟩
    rcases hR_mem (Pi.single a 1) with ⟨y, hy⟩
    have hu : PL *ᵥ y ∈ VL := by simpa [PL, Matrix.mulVec_mulVec] using hUL_mem (SL *ᵥ y)
    have hLu : Lmat *ᵥ (PL *ᵥ y) = Pi.single a 1 := by
      have hPL2 : PL * PL = PL := by simp [PL, Matrix.mul_assoc, ← Matrix.mul_assoc SL, hSLU]
      calc Lmat *ᵥ (PL *ᵥ y) = S *ᵥ ((PR * (PL * PL)) *ᵥ y) := by
            simp [Lmat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = S *ᵥ (R *ᵥ Pi.single a 1) := by rw [hPL2]; exact congrArg (S *ᵥ ·) hy
        _ = Pi.single a 1 := by rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
    have hv : PRᵀ *ᵥ (Sᵀ *ᵥ Pi.single b 1) ∈ VR := by
      simpa [PR, Matrix.mulVec_mulVec] using hUR_mem (SR *ᵥ (Sᵀ *ᵥ Pi.single b 1))
    have hRPR : PR * R = R := Matrix.toLin'.injective <| LinearMap.ext fun z ↦ by
      have hPR2 : PR * PR = PR := by
        simpa [PR, Matrix.transpose_mul] using congrArg Matrix.transpose
          (show (UR * SR) * (UR * SR) = UR * SR by simp [Matrix.mul_assoc, ← Matrix.mul_assoc SR,
            hSRU])
      rcases hR_mem z with ⟨w, hw⟩; change (PR * R) *ᵥ z = R *ᵥ z
      rw [← Matrix.mulVec_mulVec, ← hw, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPR2]
    have hRv : Rᵀ *ᵥ (PRᵀ *ᵥ (Sᵀ *ᵥ Pi.single b 1)) = Pi.single b 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul, hRPR, hSR, Matrix.transpose_one, Matrix.one_mulVec]
    have hsingle : Matrix.single a b (1 : ℂ) =
        Lmat * Matrix.vecMulVec (PL *ᵥ y) (PRᵀ *ᵥ (Sᵀ *ᵥ Pi.single b 1)) * R := by
      rw [← vecMulVec_mulVec_tr, hLu, hRv]; ext i j
      simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj, Ne.symm]
    rw [hsingle]
    have hmap : ∀ M ∈ Kraus.wordSpan C (LA + 2),
        Lmat * M * R ∈ Kraus.wordSpan B (LA + 2) := by
      intro M hM; induction hM using Submodule.span_induction with
      | mem _ hX => rcases hX with ⟨s, rfl⟩; rw [← hevalB (List.ofFn s) (by simp)]; exact
          Submodule.subset_span ⟨s, rfl⟩
      | zero => simp
      | add _ _ _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
      | smul _ _ _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
    exact hmap _ (hC_outer _ hu _ hv)
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    obtain ⟨L₂, hL₂, hAinj2⟩ := hLA_ex.block (by decide : 0 < 2)
    have hM2 : 2 ≤ L₂ * 2 := by omega
    have : NeZero (L₂ * 2) := ⟨by omega⟩
    have hA_ne := mpv_ne_zero_of_block_two hD hAinj2
    have hC_ne : (mpv C : (Fin (L₂ * 2) → Fin d) → ℂ) ≠ 0 := fun hz ↦ by
      have hmul := (mpo_mulVec_mpv (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) A (L₂ * 2)).trans hz
      have hinv := Matrix.mem_unitaryGroup_iff'.mp (mpo_edgeMPU_mem_unitaryGroup hM2 ed)
      rw [Matrix.star_eq_conjTranspose] at hinv
      exact hA_ne (by
        calc mpv A = ((mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (L₂ * 2))ᴴ *
                mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (L₂ * 2)) *ᵥ mpv A := by
              rw [hinv, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero])
    exact hC_ne ((hmpvB (L₂ * 2) (by omega)).symm.trans (funext fun σ ↦ by
      simp [mpv_eq, coeff_eq, Matrix.trace, Matrix.diag, hr_eq]))
  exact ⟨r, hr_pos, hr_le, B, hBnorm, hmpvB⟩

/-! ### Three-site-blocked nearest-neighbour Hamiltonian conjugation -/

private def win4in6 (s : Fin 3) : Fin 4 ↪ Fin 6 :=
  ⟨fun i ↦ ⟨s.val + i.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)⟩

/-- Reindexing equivalence identifying `N` blocked three-site supersites `Fin (d ^ 3)` with a
chain of `N * 3` sites `Fin d`. -/
def chain3Equiv (d N : ℕ) : (Fin N → Fin (d ^ 3)) ≃ (Fin (N * 3) → Fin d) :=
  (Equiv.piCongrRight fun _ ↦ (blockFinEquiv d 3).symm).trans (Kraus.blockConfigEquiv (Fin d) N 3)

/-- Three-site-blocked nearest-neighbour interaction obtained by conjugating a two-site
interaction `h` by `edgeMPU Q₀ Q₁ Φ`, averaging the three 4-site terms inside each 6-site
window of two adjacent 3-site blocks (`arXiv:2404.15883`, §6.3). -/
def edgeConj3 {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ)
    (h : MPOTensor.ChainOperator d 2) : MPOTensor.ChainOperator (d ^ 3) 2 :=
  ((1 / 3 : ℝ) : ℂ) • ((∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
    (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
      (edge4Op Q₀ Q₁ Φ)ᴴ)).submatrix (chain3Equiv d 2) (chain3Equiv d 2))

/-- `edgeConj3` preserves Hermiticity (`arXiv:2404.15883`, §6.3). -/
theorem edgeConj3_isHermitian {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ)
    {h : MPOTensor.ChainOperator d 2} (hh : h.IsHermitian) :
    (edgeConj3 Q₀ Q₁ Φ h).IsHermitian := by
  have hsum : (∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
      (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        (edge4Op Q₀ Q₁ Φ)ᴴ))ᴴ =
      ∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
        (edge4Op Q₀ Q₁ Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
          (edge4Op Q₀ Q₁ Φ)ᴴ) := by
    rw [Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← placeAlong_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← placeAlong_conjTranspose, hh.eq, Matrix.mul_assoc]
  rw [Matrix.IsHermitian, edgeConj3, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_submatrix, hsum]

/-- `edgeConj3` is non-expansive in the `L²` operator norm (`arXiv:2404.15883`, §6.3). -/
theorem norm_edgeConj3_le {d : ℕ} (ed : EdgeMPUData d) (h : MPOTensor.ChainOperator d 2) :
    ‖edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h‖ ≤ ‖h‖ := by
  let V : unitary (Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) :=
    ⟨edge4Op ed.Q₀ ed.Q₁ ed.Φ, edge4Op_mem_unitaryGroup ed⟩
  rw [edgeConj3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∀ A : MPOTensor.ChainOperator d 6,
      A.submatrix (chain3Equiv d 2) (chain3Equiv d 2) =
        Matrix.reindex (chain3Equiv d 2).symm (chain3Equiv d 2).symm A from fun _ ↦ rfl,
    Matrix.l2_opNorm_reindex_equiv]
  have hsum : ‖∑ s : Fin 3, placeAlong (X := fun _ : Fin 6 ↦ Fin d) (win4in6 s)
      (edge4Op ed.Q₀ ed.Q₁ ed.Φ * placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        (edge4Op ed.Q₀ ed.Q₁ ed.Φ)ᴴ)‖ ≤ ∑ _s : Fin 3, ‖h‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_placeAlong_le _ _).trans ?_)
    have hc : ‖(V : Matrix _ _ ℂ) *
        placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h *
        ((star V : unitary _) : Matrix _ _ ℂ)‖ =
        ‖placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h‖ := by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hc.le.trans (norm_placeAlong_le _ _)
  have h3 : (∑ _s : Fin 3, ‖h‖) = 3 * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hsum.trans_eq h3) (by positivity : (0 : ℝ) ≤ 1 / 3)]

/-- `edgeConj3 Q₀ Q₁ Φ` is continuous on finite-dimensional two-site operators
(`arXiv:2404.15883`, §6.3). -/
theorem continuous_edgeConj3 {d : ℕ} (Q₀ Q₁ Φ : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (edgeConj3 Q₀ Q₁ Φ) := by
  let L : MPOTensor.ChainOperator d 2 →ₗ[ℂ] MPOTensor.ChainOperator (d ^ 3) 2 :=
    { toFun := edgeConj3 Q₀ Q₁ Φ
      map_add' := fun x y ↦ by
        ext σ τ; simp [edgeConj3, placeAlong_add, Matrix.add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext σ τ; simp [edgeConj3, placeAlong_smul, ← Finset.smul_sum]; ring }
  exact L.continuous_of_finiteDimensional

/-- Exact periodic Hamiltonian conjugation for `edgeConj3` on rings of `N ≥ 2` three-site blocks
(`arXiv:2404.15883`, §6.3). -/
theorem hamiltonian_edgeConj3 {d N : ℕ} [NeZero N] (h2N : 2 ≤ N) (ed : EdgeMPUData d)
    (h : MPOTensor.ChainOperator d 2) :
    haveI : NeZero (N * 3) := ⟨by omega⟩
    (Interaction.translationInvariant N (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h)).hamiltonian =
      ((1 / 3 : ℝ) : ℂ) •
        ((mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3) *
          (Interaction.translationInvariant (N * 3) h).hamiltonian *
          (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) (N * 3))ᴴ).submatrix
            (chain3Equiv d N) (chain3Equiv d N)) := by
  have : NeZero (N * 3) := ⟨by omega⟩
  have h6 : 6 ≤ N * 3 := by omega
  have h2M : 2 ≤ N * 3 := by omega
  have h4M : 4 ≤ N * 3 := by omega
  let conj4 := edge4Op ed.Q₀ ed.Q₁ ed.Φ *
    placeAlong (X := fun _ : Fin 4 ↦ Fin d) (edgeWin4Emb 1) h * (edge4Op ed.Q₀ ed.Q₁ ed.Φ)ᴴ
  have hplace (k : Fin N) (X : MPOTensor.ChainOperator d 6) :
      placeAlong (X := fun _ : Fin N ↦ Fin (d ^ 3)) (ringWindow h2N k)
        (X.submatrix (chain3Equiv d 2) (chain3Equiv d 2)) =
      (placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d)
        (ringWindow h6 ⟨k.val * 3, by omega⟩) X).submatrix
          (chain3Equiv d N) (chain3Equiv d N) := by
    have hw (t : Fin (2 * 3)) :
        finProdFinEquiv.symm (ringWindow h6 ⟨k.val * 3, by omega⟩ t) =
          (ringWindow h2N k ((finProdFinEquiv (m := 2) (n := 3)).symm t).1,
            ((finProdFinEquiv (m := 2) (n := 3)).symm t).2) := by
      apply finProdFinEquiv.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
      simp only [ringWindow_apply, Fin.val_add, Fin.val_castLE, finProdFinEquiv, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, Fin.val_mk]
      change (k.val * 3 + t.val) % (N * 3) = t.val % 3 + 3 * ((k.val + t.val / 3) % N)
      by_cases ht : t.val < 3
      · rw [Nat.div_eq_of_lt ht, add_zero, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt k.isLt,
          Nat.mod_eq_of_lt (by omega)]; omega
      · have hq : t.val / 3 = 1 := by omega
        rw [hq]; by_cases hk : k.val + 1 < N
        · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k.val + 1 = N by omega, Nat.mod_self, mul_zero, add_zero,
            show k.val * 3 + t.val = (t.val - 3) + N * 3 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
    ext σ τ; rw [Matrix.submatrix_apply, placeAlong_apply, placeAlong_apply]
    have hcond : (∀ v : Fin N, (∀ u : Fin 2, ringWindow h2N k u ≠ v) → σ v = τ v) ↔
        ∀ m : Fin (N * 3), (∀ t : Fin 6, ringWindow h6 ⟨k.val * 3, by omega⟩ t ≠ m) →
          chain3Equiv d N σ m = chain3Equiv d N τ m := by
      constructor
      · intro h1 m hm; simp only [chain3Equiv, Equiv.trans_apply, Kraus.blockConfigEquiv_apply,
          Equiv.piCongrRight_apply, Pi.map_apply]
        rw [h1 _ fun u hu ↦ hm (finProdFinEquiv (m := 2) (n := 3) (u, (finProdFinEquiv.symm m).2))
          (finProdFinEquiv.symm.injective (by rw [hw, Equiv.symm_apply_apply, hu]))]
      · intro h2 v hv; apply (blockFinEquiv d 3).symm.injective; funext r
        have hm := h2 (finProdFinEquiv (v, r)) fun t ht ↦ by
          have hp := congrArg finProdFinEquiv.symm ht
          rw [hw, Equiv.symm_apply_apply] at hp; exact hv _ (congrArg Prod.fst hp)
        simpa [chain3Equiv, Kraus.blockConfigEquiv_apply] using hm
    split_ifs with h1 h2 h2
    · rw [Matrix.submatrix_apply]; congr 1 <;>
        (funext t; simp only [chain3Equiv, Equiv.trans_apply, Kraus.blockConfigEquiv_apply,
          Equiv.piCongrRight_apply, Pi.map_apply, hw])
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl
  have hH_L : (Interaction.translationInvariant N (edgeConj3 ed.Q₀ ed.Q₁ ed.Φ h)).hamiltonian =
      ((1 / 3 : ℝ) : ℂ) • ((∑ k : Fin N, ∑ s : Fin 3,
        placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d)
          (ringWindow h4M (finProdFinEquiv (k, s))) conj4).submatrix
            (chain3Equiv d N) (chain3Equiv d N)) := by
    change ∑ k : Fin N, (Interaction.translationInvariant N _).term k = _
    simp_rw [Interaction.translationInvariant_term_of_le _ h2N, edgeConj3, placeAlong_smul,
      ← Finset.smul_sum, hplace, placeAlong_sum, ← Matrix.submatrix_sum]
    refine congrArg (fun M : MPOTensor.ChainOperator d (N * 3) ↦
        ((1 / 3 : ℝ) : ℂ) • M.submatrix (chain3Equiv d N) (chain3Equiv d N))
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    have hemb : (win4in6 s).trans (ringWindow h6 ⟨k.val * 3, by omega⟩) =
        ringWindow h4M (finProdFinEquiv (k, s)) := by
      ext i
      simp only [Function.Embedding.trans_apply, ringWindow_apply, win4in6, Fin.val_add,
        Fin.val_castLE, finProdFinEquiv, Equiv.coe_fn_mk]
      exact congrArg (· % (N * 3)) (by change k.val * 3 + (s.val + i.val) = _; omega)
    rw [placeAlong_placeAlong, hemb]
  rw [hH_L]; change _ = ((1 / 3 : ℝ) : ℂ) • ((mpo _ (N * 3) *
    (∑ j : Fin (N * 3), (Interaction.translationInvariant (N * 3) h).term j) *
      (mpo _ (N * 3))ᴴ).submatrix _ _)
  congr 2; rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Interaction.translationInvariant_term_of_le _ h2M]
  rw [← Fintype.sum_prod_type']; simp only [Prod.mk.eta]
  rw [Equiv.sum_comp (finProdFinEquiv (m := N) (n := 3))
    (fun j ↦ placeAlong (X := fun _ : Fin (N * 3) ↦ Fin d) (ringWindow h4M j) conj4)]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin (N * 3))) _ _ fun j ↦
    (mpo_edgeMPU_conj_placeAlong_two h6 ed j h).symm

end ControlledZGauging
