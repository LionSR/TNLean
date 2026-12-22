/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.ControlledZ.ControlledZEdgeMPU
import TNLean.MPS.Examples.ControlledZ.ControlledZSimpsLSymbolBridge
import TNLean.MPS.Examples.ControlledZ.ControlledZToffoliDisentangling

/-!
# Isometric MPO-intertwining embeddings and extended `ℤ₂ × ℤ₂` symmetry family

Constructs the isometric MPO-intertwining embedding predicate `IsMPOIntertwiningEmbedding`
(with `isMPOIntertwiningEmbedding_isNormal`) and the extended common-space `ℤ₂ × ℤ₂` MPO
representation (`extOp`, `extEdgeData`, `extFamily`, `extFusionData`, `mpo_extFamily_eq_conj`,
`isMPOIntertwiningEmbedding_extFamily`, `extFamily_isNormalRepresentation`) on `im E₁ ⊕ im E₂`
used by `ControlledZSimpsConversePath`.

## References
* Stephen, arXiv:2404.15883, §§3.4, 6.3; Franco Rubio–Bochniak–Cirac, arXiv:2502.20257,
  line 3970.
* Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, §§4–5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open ManyBody MPOTensor MPOTensor.GroupFamily MPSTensor MPTensor ScalarCohomology
open TNLean.MPS.LSymbolBlocking
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker ScalarCohomology

namespace ControlledZGauging
-- `Finset.univ_eq_empty` searches for an `IsEmpty` instance at every sum.
attribute [-simp] Finset.univ_eq_empty

/-! ### Isometric MPO-intertwining embeddings and normality transport -/

/-- Isometric physical embedding `E : Fin d₀ → Fin d` intertwining `(F₀, fd₀)` and `(F, fd)`
letterwise on `im E` with shared virtual bond dimensions and fusion caps, transporting
`FixesMPV`, `ActionData`, and exact `L`-symbols without closed-fusion or closed-action premises
(`arXiv:2203.12563v3`, §5; `arXiv:2404.15883`, §6.3). -/
def IsMPOIntertwiningEmbedding {G : Type} [Group G] {d₀ d : ℕ}
    (F₀ : GroupFamily G (Fin d₀)) (fd₀ : F₀.FusionData)
    (F : GroupFamily G (Fin d)) (fd : F.FusionData) (E : Matrix (Fin d) (Fin d₀) ℂ) : Prop :=
  Eᴴ * E = 1 ∧ ∃ hbd : F.bondDim = F₀.bondDim,
    (∀ g i j, (∑ k : Fin d, E k j • F.tensor g (i, k)) =
      (∑ j' : Fin d₀, E i j' • F₀.tensor g (j', j)).submatrix
        (finCongr (congrFun hbd g)) (finCongr (congrFun hbd g))) ∧
    (∀ g h, fd.V g h = (fd₀.V g h).submatrix (finCongr (congrFun hbd (g * h)))
      (finProdFinEquiv.symm.trans ((Equiv.prodCongr (finCongr (congrFun hbd g))
        (finCongr (congrFun hbd h))).trans finProdFinEquiv)))

/-- An MPO-intertwining embedding transports `Kraus.IsNormal` forward. -/
theorem isMPOIntertwiningEmbedding_isNormal {G : Type} [Group G] {d₀ d : ℕ}
    {F₀ : GroupFamily G (Fin d₀)} {fd₀ : F₀.FusionData} {F : GroupFamily G (Fin d)}
    {fd : F.FusionData} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hemb : IsMPOIntertwiningEmbedding F₀ fd₀ F fd E) (g : G)
    (hN₀ : Kraus.IsNormal (F₀.tensor g)) : Kraus.IsNormal (F.tensor g) := by
  rcases F with ⟨bd, hbd_pos, T⟩; rcases hemb with ⟨hE, hbd, hT, -⟩
  dsimp only at hbd; subst hbd
  have hT' (i j) : ∑ k, E k j • T g (i, k) = ∑ j', E i j' • F₀.tensor g (j', j) := by
    simpa using hT g i j
  have h1 (i' j : Fin d₀) : F₀.tensor g (i', j) ∈ Kraus.wordSpan (T g) 1 := by
    have hsum : F₀.tensor g (i', j) = ∑ i, ∑ k, (star (E i i') * E k j) • T g (i, k) := by
      simp_rw [mul_smul, ← Finset.smul_sum, hT', Finset.smul_sum, ← mul_smul]
      rw [Finset.sum_comm]
      have hent (j') : (∑ i, star (E i i') * E i j') = if i' = j' then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hE i') j'
      simp_rw [← Finset.sum_smul, hent, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hsum]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (by
        simpa [Kraus.evalWord_cons] using Kraus.evalWord_mem_wordSpan (T g) [(i, k)])
  have hmul_span {L : ℕ} {x y : Matrix (Fin (F₀.bondDim g)) (Fin (F₀.bondDim g)) ℂ}
      (hx : x ∈ Kraus.wordSpan (T g) 1) (hy : y ∈ Kraus.wordSpan (T g) L) :
      x * y ∈ Kraus.wordSpan (T g) (L + 1) := by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨a, rfl⟩
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨b, rfl⟩; rw [← Kraus.evalWord_append]
        simpa [Nat.add_comm] using Kraus.evalWord_mem_wordSpan (T g) (List.ofFn a ++ List.ofFn b)
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [Matrix.mul_add]; exact Submodule.add_mem _ h1 h2
      | smul _ _ _ h1 => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
    | smul _ _ _ h1 => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1
  have hle (L : ℕ) : Kraus.wordSpan (F₀.tensor g) L ≤ Kraus.wordSpan (T g) L := by
    rw [Kraus.wordSpan, Submodule.span_le]; rintro _ ⟨s, rfl⟩
    induction L with
    | zero => exact Kraus.evalWord_mem_wordSpan (T g) []
    | succ L ih =>
      dsimp only; rw [List.ofFn_succ, Kraus.evalWord_cons]
      exact hmul_span (h1 (s 0).1 (s 0).2) (ih fun k ↦ s k.succ)
  obtain ⟨L, hL, hInj⟩ := hN₀
  exact ⟨L, hL, eq_top_iff.mpr (hInj.symm.le.trans (hle L))⟩

/-! ### Isometric subspace extension of boundary operators -/

private def extOp1 {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (E : Matrix (Fin m) α ℂ) (X : Matrix α α ℂ) (c : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  E * X * Eᴴ + c • (1 - E * Eᴴ)

private lemma extProj_laws {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix (Fin m) α ℂ} (hE : Eᴴ * E = 1) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) - E * Eᴴ) * E = 0 ∧
    Eᴴ * ((1 : Matrix (Fin m) (Fin m) ℂ) - E * Eᴴ) = 0 ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) - E * Eᴴ) * (1 - E * Eᴴ) = 1 - E * Eᴴ :=
  ⟨by simp [Matrix.sub_mul, Matrix.mul_assoc, hE],
   by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hE],
   by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        show Eᴴ * (E * Eᴴ) = Eᴴ by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]]⟩

private lemma extOp1_mul {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix (Fin m) α ℂ} (hE : Eᴴ * E = 1) (X Y : Matrix α α ℂ) (c d : ℂ) :
    extOp1 E X c * extOp1 E Y d = extOp1 E (X * Y) (c * d) := by
  let P : Matrix (Fin m) (Fin m) ℂ := 1 - E * Eᴴ
  obtain ⟨hPE, hEP, hPP⟩ := extProj_laws hE; have hPP' : P * P = P := hPP
  have h1 : (E * X * Eᴴ) * (E * Y * Eᴴ) = E * (X * Y) * Eᴴ := by
    rw [Matrix.mul_assoc (E * X), ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Eᴴ, hE]
    simp only [Matrix.one_mul, Matrix.mul_assoc]
  change (E * X * Eᴴ + c • P) * (E * Y * Eᴴ + d • P) = E * (X * Y) * Eᴴ + (c * d) • P
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h1, hPP',
    show (E * X * Eᴴ) * P = 0 by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hEP, Matrix.mul_zero, Matrix.mul_zero],
    show P * (E * Y * Eᴴ) = 0 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPE, Matrix.zero_mul, Matrix.zero_mul],
    smul_zero, add_zero, zero_add, mul_comm d c]

private lemma extOp1_conj_U {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {E : Matrix (Fin m) α ℂ} (hE : Eᴴ * E = 1)
    {Um : Matrix (Fin m) (Fin m) ℂ} {U₀ : Matrix α α ℂ}
    (hUm : Um ∈ Matrix.unitaryGroup (Fin m) ℂ) (hU₀ : U₀ ∈ Matrix.unitaryGroup α ℂ)
    (hCov : Um * E = E * U₀) {X Z : Matrix α α ℂ} {c : ℂ} (hXZ : X * U₀ = Z * U₀ * X) :
    extOp1 E X c * Um = extOp1 E Z 1 * Um * extOp1 E X c := by
  have hUmL : Umᴴ * Um = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUm
  have hU₀R : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀
  have hA : Eᴴ * Um = U₀ * Eᴴ := by
    have h1 : Umᴴ * E = E * U₀ᴴ := by
      calc Umᴴ * E = Umᴴ * E * (U₀ * U₀ᴴ) := by rw [hU₀R, Matrix.mul_one]
        _ = Umᴴ * (Um * E) * U₀ᴴ := by
              rw [← Matrix.mul_assoc, Matrix.mul_assoc Umᴴ, ← hCov]
        _ = E * U₀ᴴ := by rw [← Matrix.mul_assoc, hUmL, Matrix.one_mul]
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h1
  let P : Matrix (Fin m) (Fin m) ℂ := 1 - E * Eᴴ
  obtain ⟨hPE, hEP, hPP⟩ := extProj_laws hE; have hPP' : P * P = P := hPP
  have hUP : Um * P = P * Um := by
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; congr 1
    rw [← Matrix.mul_assoc, hCov, Matrix.mul_assoc, ← hA, Matrix.mul_assoc]
  have hUext : Um * extOp1 E X c = E * (U₀ * X) * Eᴴ + c • (P * Um) := by
    change Um * (E * X * Eᴴ + c • P) = _
    rw [Matrix.mul_add, Matrix.mul_smul, hUP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCov]
    simp only [Matrix.mul_assoc]
  have h1 : (E * Z * Eᴴ) * (E * (U₀ * X) * Eᴴ) = E * X * Eᴴ * Um := by
    calc _ = E * Z * ((Eᴴ * E) * (U₀ * X * Eᴴ)) := by simp only [Matrix.mul_assoc]
      _ = E * (Z * U₀ * X) * Eᴴ := by rw [hE, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = E * X * Eᴴ * Um := by
          rw [← hXZ, ← Matrix.mul_assoc, Matrix.mul_assoc (E * X), ← hA]
          simp only [Matrix.mul_assoc]
  have h2 : (E * Z * Eᴴ) * (P * Um) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEP, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_zero]
  have h3 : P * (E * (U₀ * X) * Eᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPE, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_assoc, hUext]
  change (E * X * Eᴴ + c • P) * Um =
    (E * Z * Eᴴ + (1 : ℂ) • P) * (E * (U₀ * X) * Eᴴ + c • (P * Um))
  simp only [Matrix.add_mul, Matrix.mul_add, one_smul, Matrix.mul_smul, Matrix.smul_mul,
    h1, h2, h3, ← Matrix.mul_assoc P P, hPP', add_zero, zero_add]

/-- Extend a matrix `X` diagonally across two orthogonal isometric subspaces `im E₁ ⊕ im E₂`
and by scalar `c` on the orthogonal complement. -/
def extOp {m n : ℕ} (E₁ E₂ : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  extOp1 (Matrix.fromCols E₁ E₂) (Matrix.fromBlocks X 0 0 X) c

private lemma fromCols_isometry {m n : ℕ} {E₁ E₂ : Matrix (Fin m) (Fin n) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0) :
    (Matrix.fromCols E₁ E₂)ᴴ * Matrix.fromCols E₁ E₂ = 1 := by
  have h21 : E₂ᴴ * E₁ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose horth
  ext a b; rcases a with a | a <;> rcases b with b | b
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hE₁ a) b
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun horth a) b
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h21 a) b
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hE₂ a) b

private lemma extOp_add {m n : ℕ} (E₁ E₂ : Matrix (Fin m) (Fin n) ℂ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ) :
    extOp E₁ E₂ X c + extOp E₁ E₂ Y d = extOp E₁ E₂ (X + Y) (c + d) := by
  have hblk : Matrix.fromBlocks (X + Y) 0 0 (X + Y) =
      Matrix.fromBlocks X 0 0 X + Matrix.fromBlocks Y 0 0 Y := by simp [Matrix.fromBlocks_add]
  simp only [extOp, extOp1, hblk, Matrix.mul_add, Matrix.add_mul, add_smul]; abel

private lemma extOp_one {m n : ℕ} (E₁ E₂ : Matrix (Fin m) (Fin n) ℂ) :
    extOp E₁ E₂ 1 1 = 1 := by
  simp only [extOp, extOp1, Matrix.fromBlocks_one, Matrix.mul_one, one_smul]; abel
private lemma extOp_zero {m n : ℕ} (E₁ E₂ : Matrix (Fin m) (Fin n) ℂ) :
    extOp E₁ E₂ 0 0 = 0 := by simp [extOp, extOp1, Matrix.fromBlocks_zero]
private lemma extOp_conjTranspose {m n : ℕ} (E₁ E₂ : Matrix (Fin m) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (extOp E₁ E₂ X c)ᴴ = extOp E₁ E₂ Xᴴ (star c) := by
  simp only [extOp, extOp1, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.mul_assoc]

private lemma extOp_mul {m n : ℕ} {E₁ E₂ : Matrix (Fin m) (Fin n) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (X Y : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ) :
    extOp E₁ E₂ X c * extOp E₁ E₂ Y d = extOp E₁ E₂ (X * Y) (c * d) := by
  rw [extOp, extOp, extOp1_mul (fromCols_isometry hE₁ hE₂ horth), extOp]
  simp [Matrix.fromBlocks_multiply]

/-- `extOp E₁ E₂ X c` intertwines `E₁` and `E₂` with `X`. -/
theorem extOp_mul_emb {m n : ℕ} {E₁ E₂ : Matrix (Fin m) (Fin n) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    extOp E₁ E₂ X c * E₁ = E₁ * X ∧ extOp E₁ E₂ X c * E₂ = E₂ * X := by
  have htot : extOp E₁ E₂ X c * Matrix.fromCols E₁ E₂ =
      Matrix.fromCols E₁ E₂ * Matrix.fromBlocks X 0 0 X := by
    simp only [extOp, extOp1, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, fromCols_isometry hE₁ hE₂ horth, Matrix.mul_one, sub_self, smul_zero,
      add_zero]
  exact ⟨by ext i j; simpa [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks] using
      congrFun (congrFun htot i) (Sum.inl j),
    by ext i j; simpa [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks] using
      congrFun (congrFun htot i) (Sum.inr j)⟩

private lemma extOp_conj_U {m n : ℕ} {E₁ E₂ : Matrix (Fin m) (Fin n) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    {Um : Matrix (Fin m) (Fin m) ℂ} {U₀ : Matrix (Fin n) (Fin n) ℂ}
    (hUm : Um ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hCov₁ : Um * E₁ = E₁ * U₀) (hCov₂ : Um * E₂ = E₂ * U₀)
    {X Z : Matrix (Fin n) (Fin n) ℂ} (c : ℂ) (hXZ : X * U₀ = Z * U₀ * X) :
    extOp E₁ E₂ X c * Um = extOp E₁ E₂ Z 1 * Um * extOp E₁ E₂ X c := by
  have hU₀2 : Matrix.fromBlocks U₀ 0 0 U₀ ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply,
      show U₀ * U₀ᴴ = 1 by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀]
    simp [Matrix.fromBlocks_one]
  have hCov : Um * Matrix.fromCols E₁ E₂ =
      Matrix.fromCols E₁ E₂ * Matrix.fromBlocks U₀ 0 0 U₀ := by
    ext i s; rcases s with j | j
    · simpa [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks] using
        congrFun (congrFun hCov₁ i) j
    · simpa [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks] using
        congrFun (congrFun hCov₂ i) j
  exact extOp1_conj_U (fromCols_isometry hE₁ hE₂ horth) hUm hU₀2 hCov
    (by simp [Matrix.fromBlocks_multiply, hXZ])

/-! ### Extended common-space `ℤ₂ × ℤ₂` MPO representation and fusion data -/

private def extEdgeDataOf {m n : ℕ} {E₁ E₂ : Matrix (Fin m) (Fin n) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (ed : EdgeMPUData n) : EdgeMPUData m where
  Q₀ := extOp E₁ E₂ ed.Q₀ 1
  Q₁ := extOp E₁ E₂ ed.Q₁ 0
  Φ := extOp E₁ E₂ ed.Φ 1
  hsum := by rw [extOp_add, ed.hsum, add_zero, extOp_one]
  hQ0 := by rw [extOp_mul hE₁ hE₂ horth, ed.hQ0, mul_one]
  hQ1 := by rw [extOp_mul hE₁ hE₂ horth, ed.hQ1, mul_zero]
  hQ01 := by rw [extOp_mul hE₁ hE₂ horth, ed.hQ01, mul_zero, extOp_zero]
  hQ10 := by rw [extOp_mul hE₁ hE₂ horth, ed.hQ10, zero_mul, extOp_zero]
  hQ0H := by rw [extOp_conjTranspose, ed.hQ0H, star_one]
  hQ1H := by rw [extOp_conjTranspose, ed.hQ1H, star_zero]
  hΦU := by
    rw [extOp_conjTranspose, extOp_mul hE₁ hE₂ horth, ed.hΦU, star_one, mul_one, extOp_one]
  hC0 := by rw [extOp_mul hE₁ hE₂ horth, extOp_mul hE₁ hE₂ horth, ed.hC0]
  hC1 := by
    rw [extOp_mul hE₁ hE₂ horth, extOp_mul hE₁ hE₂ horth, ed.hC1, mul_zero, zero_mul]

/-- Extended `EdgeMPUData m` lifting `blockQ₀`, `blockQ₁`, `blockΦ` across
`im E₁ ⊕ im E₂` (`arXiv:2404.15883`, §6.3). -/
def extEdgeData {m L₀ : ℕ} (hL₀ : 0 < L₀) {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0) :
    EdgeMPUData m := extEdgeDataOf hE₁ hE₂ horth (blockEdgeData hL₀)

private lemma extCommLaws {m L₀ : ℕ} (hL₀ : 0 < L₀)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    (extOp E₁ E₂ (blockZ₀ hL₀) 1)ᴴ * extOp E₁ E₂ (blockZ₀ hL₀) 1 = 1 ∧
    extOp E₁ E₂ (blockZ₀ hL₀) 1 * extOp E₁ E₂ (blockZ₀ hL₀) 1 = 1 ∧
    extOp E₁ E₂ (blockZ₀ hL₀) 1 * extOp E₁ E₂ (blockQ₀ hL₀) 1 =
      extOp E₁ E₂ (blockQ₀ hL₀) 1 * extOp E₁ E₂ (blockZ₀ hL₀) 1 ∧
    extOp E₁ E₂ (blockZ₀ hL₀) 1 * extOp E₁ E₂ (blockQ₁ hL₀) 0 =
      extOp E₁ E₂ (blockQ₁ hL₀) 0 * extOp E₁ E₂ (blockZ₀ hL₀) 1 ∧
    extOp E₁ E₂ (blockZ₀ hL₀) 1 * extOp E₁ E₂ (blockΦ hL₀) 1 =
      extOp E₁ E₂ (blockΦ hL₀) 1 * extOp E₁ E₂ (blockZ₀ hL₀) 1 ∧
    extOp E₁ E₂ (blockQ₀ hL₀) 1 * (U g).val =
      (U g).val * extOp E₁ E₂ (blockQ₀ hL₀) 1 ∧
    extOp E₁ E₂ (blockQ₁ hL₀) 0 * (U g).val =
      (U g).val * extOp E₁ E₂ (blockQ₁ hL₀) 0 ∧
    extOp E₁ E₂ (blockZ₀ hL₀) 1 * (U g).val =
      (U g).val * extOp E₁ E₂ (blockZ₀ hL₀) 1 ∧
    extOp E₁ E₂ (blockΦ hL₀) 1 * (U g).val =
      (if g.toAdd.2 = 0 then 1 else extOp E₁ E₂ (blockZ₀ hL₀) 1) * (U g).val *
        extOp E₁ E₂ (blockΦ hL₀) 1 := by
  have hc := block_onsite_comm_laws hL₀ g
  have hcomm (X : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ) (c : ℂ)
      (hX : (onsiteZ2SqBlock L₀ g).val * X = X * (onsiteZ2SqBlock L₀ g).val) :
      extOp E₁ E₂ X c * (U g).val = (U g).val * extOp E₁ E₂ X c := by
    have h2 := extOp_conj_U hE₁ hE₂ horth (U g).property (onsiteZ2SqBlock L₀ g).property
      (hCov₁ g) (hCov₂ g) (X := X) (Z := 1) c (by rw [Matrix.one_mul]; exact hX.symm)
    rwa [extOp_one, Matrix.one_mul] at h2
  refine ⟨by rw [extOp_conjTranspose, extOp_mul hE₁ hE₂ horth, hc.2.1, star_one, mul_one,
      extOp_one],
    by rw [extOp_mul hE₁ hE₂ horth, hc.2.2.1, mul_one, extOp_one],
    by rw [extOp_mul hE₁ hE₂ horth, extOp_mul hE₁ hE₂ horth, hc.2.2.2.1],
    by rw [extOp_mul hE₁ hE₂ horth, extOp_mul hE₁ hE₂ horth, hc.2.2.2.2.1, mul_zero,
      zero_mul],
    by rw [extOp_mul hE₁ hE₂ horth, extOp_mul hE₁ hE₂ horth, hc.2.2.2.2.2.1],
    hcomm _ 1 hc.2.2.2.2.2.2.1, hcomm _ 0 hc.2.2.2.2.2.2.2.1, hcomm _ 1 hc.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [show (if g.toAdd.2 = 0 then (1 : Matrix (Fin m) (Fin m) ℂ)
      else extOp E₁ E₂ (blockZ₀ hL₀) 1) =
      extOp E₁ E₂ (if g.toAdd.2 = 0 then 1 else blockZ₀ hL₀) 1 by
    by_cases hq : g.toAdd.2 = 0 <;> simp [hq, extOp_one]]
  exact extOp_conj_U hE₁ hE₂ horth (U g).property (onsiteZ2SqBlock L₀ g).property
    (hCov₁ g) (hCov₂ g) 1 hc.2.2.2.2.2.2.2.2.2

private lemma zmod2_eq_zero_or_one (q : ZMod 2) : q = 0 ∨ q = 1 := by
  fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma combinedFamily_bondDim_eq (g : Multiplicative (ZMod 2 × ZMod 2)) :
    combinedFamily.bondDim g = if g.toAdd.2 = 0 then 1 else 2 := by
  revert g; refine Multiplicative.forall_zmod_two_prod ?_ ?_ ?_ ?_ <;> decide

private def fusionVEntry (q r : Fin 2) (a : Fin (czBondDim (q + r)))
    (x : Fin (czBondDim q * czBondDim r)) : ℚ := combinedFusionV q r a x
private def fusionWEntry (q r : Fin 2) (x : Fin (czBondDim q * czBondDim r))
    (a : Fin (czBondDim (q + r))) : ℚ := combinedFusionW q r x a
private lemma combinedFusion_rational_entries : ∀ q r : Fin 2,
    (q = 1 ∧ r = 1 →
      (∀ a x, fusionVEntry q r a x = if x.val = 0 then 1 else 0) ∧
      (∀ x a, fusionWEntry q r x a = 1)) ∧
    (¬ (q = 1 ∧ r = 1) →
      (∀ a x, fusionVEntry q r a x = if a.val = x.val then 1 else 0) ∧
      (∀ x a, fusionWEntry q r x a = if x.val = a.val then 1 else 0)) := by
  decide +kernel

private lemma combinedFusion_entries (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (g.toAdd.2 = 1 ∧ h.toAdd.2 = 1 →
      (∀ a x, combinedFusionData.V g h a x = if x.val = 0 then 1 else 0) ∧
      (∀ x a, combinedFusionData.W g h x a = 1)) ∧
    (¬ (g.toAdd.2 = 1 ∧ h.toAdd.2 = 1) →
      (∀ a x, combinedFusionData.V g h a x = if a.val = x.val then 1 else 0) ∧
      (∀ x a, combinedFusionData.W g h x a = if x.val = a.val then 1 else 0)) := by
  have hite (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℚ) : ℂ) = if p then 1 else 0 := by
    split_ifs <;> [exact Rat.cast_one; exact Rat.cast_zero]
  obtain ⟨h₁, h₂⟩ := combinedFusion_rational_entries g.toAdd.2 h.toAdd.2
  exact ⟨fun hc ↦ ⟨fun a x ↦ (congrArg (Rat.cast : ℚ → ℂ) ((h₁ hc).1 a x)).trans (hite _),
      fun x a ↦ (congrArg (Rat.cast : ℚ → ℂ) ((h₁ hc).2 x a)).trans Rat.cast_one⟩,
    fun hc ↦ ⟨fun a x ↦ (congrArg (Rat.cast : ℚ → ℂ) ((h₂ hc).1 a x)).trans (hite _),
      fun x a ↦ (congrArg (Rat.cast : ℚ → ℂ) ((h₂ hc).2 x a)).trans (hite _)⟩⟩

private def extMat {m L₀ : ℕ} (hL₀ : 0 < L₀)
    (E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (l r : Fin (combinedFamily.bondDim g)) :
    Matrix (Fin m) (Fin m) ℂ :=
  if g.toAdd.2 = 0 then (U g).val
  else (if l.val = 0 then 1 else extOp E₁ E₂ (blockZ₀ hL₀) 1) * (U g).val *
    (if r.val = 0 then extOp E₁ E₂ (blockQ₀ hL₀) 1 else extOp E₁ E₂ (blockQ₁ hL₀) 0)

/-- Extended `ℤ₂ × ℤ₂` MPO family on `Fin m` with the same virtual bond dimensions as
`combinedFamily`, obtained by conjugating the common-space on-site action `U` by
`edgeMPU (extEdgeData ...)` (`arXiv:2404.15883`, §6.3). -/
def extFamily {m L₀ : ℕ} (hL₀ : 0 < L₀) (E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ) :
    GroupFamily (Multiplicative (ZMod 2 × ZMod 2)) (Fin m) where
  bondDim := combinedFamily.bondDim
  bondDim_pos := combinedFamily.bondDim_pos
  tensor g p := Matrix.of fun l r ↦ extMat hL₀ E₁ E₂ U g l r p.1 p.2

/-- Explicit fusion reductions for `extFamily` reusing `combinedFusionData.V` and
`combinedFusionData.W` (`arXiv:2404.15883`, §6.3). -/
def extFusionData {m L₀ : ℕ} (hL₀ : 0 < L₀)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val) :
    (extFamily hL₀ E₁ E₂ U).FusionData where
  V := combinedFusionData.V
  W := combinedFusionData.W
  isReduction g h := by
    let eQ₀ := extOp E₁ E₂ (blockQ₀ hL₀) 1
    let eQ₁ := extOp E₁ E₂ (blockQ₁ hL₀) 0
    let eZ₀ := extOp E₁ E₂ (blockZ₀ hL₀) 1; let hed := extEdgeData hL₀ hE₁ hE₂ horth
    obtain ⟨_, hZsq', hZQ0', hZQ1', _, _, _, hZ0Ug', _⟩ :=
      extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ g
    obtain ⟨_, _, _, _, _, hQ0Uh', hQ1Uh', _, _⟩ :=
      extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ h
    have hZsq : eZ₀ * eZ₀ = 1 := hZsq'; have hZQ0 : eZ₀ * eQ₀ = eQ₀ * eZ₀ := hZQ0'
    have hZQ1 : eZ₀ * eQ₁ = eQ₁ * eZ₀ := hZQ1'
    have hZ0Ug : eZ₀ * (U g).val = (U g).val * eZ₀ := hZ0Ug'
    have hQ0Uh : eQ₀ * (U h).val = (U h).val * eQ₀ := hQ0Uh'
    have hQ1Uh : eQ₁ * (U h).val = (U h).val * eQ₁ := hQ1Uh'
    have hQ00 : eQ₀ * eQ₀ = eQ₀ := hed.hQ0; have hQ11 : eQ₁ * eQ₁ = eQ₁ := hed.hQ1
    have hQ01 : eQ₀ * eQ₁ = 0 := hed.hQ01; have hQ10 : eQ₁ * eQ₀ = 0 := hed.hQ10
    have hQsum : eQ₀ + eQ₁ = 1 := hed.hsum; have hne1 : (1 : ZMod 2) ≠ 0 := by decide
    have hU_mul : (U g).val * (U h).val = (U (g * h)).val := by rw [map_mul]; rfl
    let B : Fin m × Fin m → Matrix (Fin (combinedFamily.bondDim g * combinedFamily.bondDim h))
        (Fin (combinedFamily.bondDim g * combinedFamily.bondDim h)) ℂ :=
      mulTensor ((extFamily hL₀ E₁ E₂ U).tensor g) ((extFamily hL₀ E₁ E₂ U).tensor h)
    have hmul_e (p : Fin m × Fin m) (l₁ r₁ : Fin (combinedFamily.bondDim g))
        (l₂ r₂ : Fin (combinedFamily.bondDim h)) :
        B p (finProdFinEquiv (l₁, l₂)) (finProdFinEquiv (r₁, r₂)) =
        (extMat hL₀ E₁ E₂ U g l₁ r₁ * extMat hL₀ E₁ E₂ U h l₂ r₂) p.1 p.2 := by
      rcases p with ⟨i, j⟩
      simp only [B, mulTensor_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.sum_apply, Matrix.kroneckerMap_apply, extFamily, Matrix.of_apply, Matrix.mul_apply]
    have hVW : combinedFusionData.V g h * combinedFusionData.W g h = 1 :=
      (combinedFusionData.isReduction g h).1
    have hgh : (g * h).toAdd.2 = g.toAdd.2 + h.toAdd.2 := rfl
    by_cases h11 : g.toAdd.2 = 1 ∧ h.toAdd.2 = 1
    · obtain ⟨hV_val, hW_val⟩ := (combinedFusion_entries g h).1 h11
      rcases h11 with ⟨hg, hh⟩
      have hgh0 : (g * h).toAdd.2 = 0 := by rw [hgh, hg, hh]; decide
      have hbdg : combinedFamily.bondDim g = 2 := by rw [combinedFamily_bondDim_eq, hg]; rfl
      have hbdh : combinedFamily.bondDim h = 2 := by rw [combinedFamily_bondDim_eq, hh]; rfl
      have hbdgh : combinedFamily.bondDim (g * h) = 1 := by
        rw [combinedFamily_bondDim_eq, hgh0]; rfl
      have h0g := combinedFamily.bondDim_pos g; have h0h := combinedFamily.bondDim_pos h
      have h1g : 1 < combinedFamily.bondDim g := by omega
      have h0gh := combinedFamily.bondDim_pos (g * h)
      have hB_simp (p : Fin m × Fin m) (l₁ r₁ : Fin (combinedFamily.bondDim g))
          (l₂ r₂ : Fin (combinedFamily.bondDim h)) :
          B p (finProdFinEquiv (l₁, l₂)) (finProdFinEquiv (r₁, r₂)) =
          if r₁.val = r₂.val then ((if l₁.val = l₂.val then 1 else eZ₀) * (U (g * h)).val *
              (if r₁.val = 0 then eQ₀ else eQ₁)) p.1 p.2 else 0 := by
        rw [hmul_e]; simp only [extMat, hg, hh, hne1, ite_false]
        let L₁ := if l₁.val = 0 then (1 : Matrix (Fin m) (Fin m) ℂ) else eZ₀
        let L₂ := if l₂.val = 0 then (1 : Matrix (Fin m) (Fin m) ℂ) else eZ₀
        let R₁ := if r₁.val = 0 then eQ₀ else eQ₁
        let R₂ := if r₂.val = 0 then eQ₀ else eQ₁
        have hQg : R₁ * (L₂ * (U h).val) = L₂ * (U h).val * R₁ := by
          dsimp only [R₁, L₂]
          by_cases hr1 : r₁.val = 0 <;> by_cases hl2 : l₂.val = 0 <;> simp only [hr1, hl2,
            ite_true, ite_false, Matrix.one_mul, hQ0Uh, hQ1Uh]
          · rw [← Matrix.mul_assoc, ← hZQ0, Matrix.mul_assoc, hQ0Uh, ← Matrix.mul_assoc]
          · rw [← Matrix.mul_assoc, ← hZQ1, Matrix.mul_assoc, hQ1Uh, ← Matrix.mul_assoc]
        have hUg : (U g).val * L₂ = L₂ * (U g).val := by
          dsimp only [L₂]; by_cases hl2 : l₂.val = 0 <;> simp [hl2, hZ0Ug.symm]
        have hstep : (L₁ * (U g).val * R₁) * (L₂ * (U h).val * R₂) =
            (L₁ * L₂) * (U (g * h)).val * (R₁ * R₂) := by
          calc _ = L₁ * (U g).val * (R₁ * (L₂ * (U h).val)) * R₂ := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [hQg]; simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (U g).val, hUg, Matrix.mul_assoc,
                  ← Matrix.mul_assoc (U g).val, hU_mul]
        change ((L₁ * (U g).val * R₁) * (L₂ * (U h).val * R₂)) p.1 p.2 = _
        rw [hstep]
        have hl12 : L₁ * L₂ = if l₁.val = l₂.val then 1 else eZ₀ := by
          dsimp only [L₁, L₂]
          rcases (show l₁.val = 0 ∨ l₁.val = 1 by omega) with h1 | h1 <;>
            rcases (show l₂.val = 0 ∨ l₂.val = 1 by omega) with h2 | h2 <;>
            simp [h1, h2, hZsq]
        have hr12 : R₁ * R₂ = if r₁.val = r₂.val then R₁ else 0 := by
          dsimp only [R₁, R₂]
          rcases (show r₁.val = 0 ∨ r₁.val = 1 by omega) with h1 | h1 <;>
            rcases (show r₂.val = 0 ∨ r₂.val = 1 by omega) with h2 | h2 <;>
            simp [h1, h2, hQ00, hQ11, hQ01, hQ10]
        rw [hl12, hr12]; by_cases hreq : r₁.val = r₂.val <;> simp [hreq, R₁]
      refine IsReduction.of_local_compression hVW (fun p ↦ ?_) (fun p q ↦ ?_)
      · change combinedFusionData.V g h * B p * combinedFusionData.W g h = _
        ext a b
        simp only [Matrix.mul_apply, hV_val, hW_val, mul_one]
        rw [Finset.sum_comm, Fintype.sum_eq_single (finProdFinEquiv (⟨0, h0g⟩, ⟨0, h0h⟩))
          fun z hz ↦ by simp [show z.val ≠ 0 from fun h0 ↦
            hz (Fin.ext (by simp [finProdFinEquiv_apply_val, h0]))]]
        simp only [finProdFinEquiv_apply_val, mul_zero, add_zero, ite_true, one_mul]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [hB_simp]; simp only [ite_true, Matrix.one_mul]
        have hpair (r₁ : Fin (combinedFamily.bondDim g)) :
            (∑ r₂ : Fin (combinedFamily.bondDim h), if r₁.val = r₂.val then
              ((U (g * h)).val * (if r₁.val = 0 then eQ₀ else eQ₁)) p.1 p.2 else 0) =
            ((U (g * h)).val * (if r₁.val = 0 then eQ₀ else eQ₁)) p.1 p.2 := by
          rw [Fintype.sum_eq_single ⟨r₁.val, by omega⟩ fun r₂ hr2 ↦
            ite_eq_right_iff.mpr fun h ↦ (hr2 (Fin.ext h.symm)).elim]
          simp only [ite_true]
        simp_rw [hpair]
        rw [Fintype.sum_eq_add (⟨0, h0g⟩ : Fin (combinedFamily.bondDim g))
          (⟨1, h1g⟩ : Fin (combinedFamily.bondDim g)) (by simp) fun r ⟨h1, h2⟩ ↦ by
            exfalso; have := r.isLt; rw [ne_eq, Fin.ext_iff] at h1 h2; dsimp only at h1 h2; omega]
        simp only [ite_true, Nat.one_ne_zero, ite_false, extFamily, Matrix.of_apply, extMat, hgh0]
        exact congrFun (congrFun (by rw [← Matrix.mul_add, hQsum, Matrix.mul_one] :
          (U (g * h)).val * eQ₀ + (U (g * h)).val * eQ₁ = (U (g * h)).val) p.1) p.2
      · change B p * combinedFusionData.W g h * combinedFusionData.V g h * B q = B p * B q
        ext x y; obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective x
        obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective y
        have hWV (u v : Fin (combinedFamily.bondDim g * combinedFamily.bondDim h)) :
            (combinedFusionData.W g h * combinedFusionData.V g h) u v =
              if v.val = 0 then 1 else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨0, h0gh⟩ fun c hc ↦
            (hc (Fin.ext (by omega))).elim]
          simp [hW_val, hV_val]
        rw [Matrix.mul_assoc (B p), Matrix.mul_assoc (B p), Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        obtain ⟨⟨m₁, m₂⟩, rfl⟩ := finProdFinEquiv.surjective m
        rw [Matrix.mul_apply, Fintype.sum_eq_single (finProdFinEquiv (⟨0, h0g⟩, ⟨0, h0h⟩))
          fun v hv ↦ by simp [hWV, show v.val ≠ 0 from fun h0 ↦
            hv (Fin.ext (by simp [finProdFinEquiv_apply_val, h0]))]]
        simp only [hWV, finProdFinEquiv_apply_val, mul_zero, add_zero, ite_true, one_mul]
        by_cases hm : m₁.val = m₂.val
        · congr 1; simp only [hB_simp, hm, ite_true]
        · simp only [hB_simp, hm, ite_false, zero_mul]
    · obtain ⟨hV1, hW1⟩ := (combinedFusion_entries g h).2 h11
      have hdim : combinedFamily.bondDim g * combinedFamily.bondDim h =
          combinedFamily.bondDim (g * h) := by
        rcases zmod2_eq_zero_or_one g.toAdd.2 with hg | hg <;>
          rcases zmod2_eq_zero_or_one h.toAdd.2 with hh | hh <;>
          first | exact (h11 ⟨hg, hh⟩).elim | simp [combinedFamily_bondDim_eq, hg, hh]
      have hB_eq (p : Fin m × Fin m)
          (x y : Fin (combinedFamily.bondDim g * combinedFamily.bondDim h)) :
          B p x y = (extFamily hL₀ E₁ E₂ U).tensor (g * h) p
            (Fin.cast hdim x) (Fin.cast hdim y) := by
        obtain ⟨⟨l₁, l₂⟩, rfl⟩ := finProdFinEquiv.surjective x
        obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective y
        rw [hmul_e]; simp only [extFamily, Matrix.of_apply, extMat]
        rcases zmod2_eq_zero_or_one g.toAdd.2 with hg | hg <;>
          rcases zmod2_eq_zero_or_one h.toAdd.2 with hh | hh
        · simp only [hg, hh, hgh, add_zero, ite_true]; rw [hU_mul]
        · have hbdg : combinedFamily.bondDim g = 1 := by rw [combinedFamily_bondDim_eq, hg]; rfl
          have hl : (Fin.cast hdim (finProdFinEquiv (l₁, l₂))).val = l₂.val := by
            simp [finProdFinEquiv_apply_val, show l₁.val = 0 by omega]
          have hr : (Fin.cast hdim (finProdFinEquiv (r₁, r₂))).val = r₂.val := by
            simp [finProdFinEquiv_apply_val, show r₁.val = 0 by omega]
          simp only [hg, hh, hgh, zero_add, ite_true, hne1, ite_false, hl, hr]
          exact congrFun (congrFun (by
            by_cases hl0 : l₂.val = 0
            · simp only [hl0, ite_true, Matrix.one_mul, ← Matrix.mul_assoc, hU_mul]
            · simp only [hl0, ite_false]
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hZ0Ug, Matrix.mul_assoc eZ₀,
                hU_mul] :
            (U g).val * ((if l₂.val = 0 then 1 else eZ₀) * (U h).val *
              (if r₂.val = 0 then eQ₀ else eQ₁)) =
              (if l₂.val = 0 then 1 else eZ₀) * (U (g * h)).val *
                (if r₂.val = 0 then eQ₀ else eQ₁)) p.1) p.2
        · have hbdh : combinedFamily.bondDim h = 1 := by rw [combinedFamily_bondDim_eq, hh]; rfl
          have hl : (Fin.cast hdim (finProdFinEquiv (l₁, l₂))).val = l₁.val := by
            simp [finProdFinEquiv_apply_val, hbdh, show l₂.val = 0 by omega]
          have hr : (Fin.cast hdim (finProdFinEquiv (r₁, r₂))).val = r₁.val := by
            simp [finProdFinEquiv_apply_val, hbdh, show r₂.val = 0 by omega]
          simp only [hg, hh, hgh, add_zero, ite_true, hne1, ite_false, hl, hr]
          exact congrFun (congrFun (by
            by_cases hr0 : r₁.val = 0
            · simp only [hr0, ite_true]
              rw [Matrix.mul_assoc, hQ0Uh, ← Matrix.mul_assoc,
                Matrix.mul_assoc (if l₁.val = 0 then 1 else eZ₀), hU_mul]
            · simp only [hr0, ite_false]
              rw [Matrix.mul_assoc, hQ1Uh, ← Matrix.mul_assoc,
                Matrix.mul_assoc (if l₁.val = 0 then 1 else eZ₀), hU_mul] :
            ((if l₁.val = 0 then 1 else eZ₀) * (U g).val *
              (if r₁.val = 0 then eQ₀ else eQ₁)) * (U h).val =
              (if l₁.val = 0 then 1 else eZ₀) * (U (g * h)).val *
                (if r₁.val = 0 then eQ₀ else eQ₁)) p.1) p.2
        · exact (h11 ⟨hg, hh⟩).elim
      refine IsReduction.of_local_compression hVW (fun p ↦ ?_) (fun p q ↦ ?_)
      · change combinedFusionData.V g h * B p * combinedFusionData.W g h = _
        ext a b; simp only [Matrix.mul_apply, hV1, hW1]
        rw [Fintype.sum_eq_single (Fin.cast hdim.symm b) fun z hz ↦ by
          simp [show z.val ≠ b.val from fun h ↦ hz (Fin.ext h)]]
        rw [Fintype.sum_eq_single (Fin.cast hdim.symm a) fun z hz ↦ by
          simp [show a.val ≠ z.val from fun h ↦ hz (Fin.ext h.symm)]]
        simp only [Fin.val_cast, ite_true, one_mul, mul_one]
        exact (hB_eq p (Fin.cast hdim.symm a) (Fin.cast hdim.symm b)).trans
          (congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl))
      · change B p * combinedFusionData.W g h * combinedFusionData.V g h * B q = B p * B q
        have hWV : combinedFusionData.W g h * combinedFusionData.V g h = 1 := by
          ext x y; simp only [Matrix.mul_apply, hW1, hV1, Matrix.one_apply, Fin.ext_iff]
          rw [Fintype.sum_eq_single (Fin.cast hdim x) fun z hz ↦ by
            simp [show x.val ≠ z.val from fun h ↦ hz (Fin.ext h.symm)]]; simp
        rw [Matrix.mul_assoc _ (combinedFusionData.W g h), hWV, Matrix.mul_one]

/-- On every ring `N ≥ 2`, `mpo (extFamily.tensor g) N` equals the `edgeMPU`-conjugate of
`(U g)^{⊗ N}` (`arXiv:2404.15883`, §6.3). -/
theorem mpo_extFamily_eq_conj {m L₀ N : ℕ} [NeZero N] (hL₀ : 0 < L₀) (h2N : 2 ≤ N)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    (g : Multiplicative (ZMod 2 × ZMod 2)) :
    let ed := extEdgeData hL₀ hE₁ hE₂ horth
    mpo ((extFamily hL₀ E₁ E₂ U).tensor g) N =
      mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N * Matrix.piKronecker (fun _ : Fin N ↦ (U g).val) *
        (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N)ᴴ := by
  intro ed
  let eZ : Matrix (Fin m) (Fin m) ℂ :=
    if g.toAdd.2 = 0 then 1 else extOp E₁ E₂ (blockZ₀ hL₀) 1
  obtain ⟨hZ0U, _, hZQ0, hZQ1, hZΦ, hQ0U, hQ1U, _, hΦU⟩ :=
    extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ g
  have hUQ0 : (U g).val * ed.Q₀ = ed.Q₀ * (U g).val := hQ0U.symm
  have hUQ1 : (U g).val * ed.Q₁ = ed.Q₁ * (U g).val := hQ1U.symm
  have hZlaws : eZ * ed.Q₀ = ed.Q₀ * eZ ∧ eZ * ed.Q₁ = ed.Q₁ * eZ ∧
      eZ * ed.Φ = ed.Φ * eZ ∧ eZᴴ * eZ = 1 := by
    by_cases hq : g.toAdd.2 = 0 <;>
      [simp [eZ, hq]; exact by simp only [eZ, hq, ite_false]; exact ⟨hZQ0, hZQ1, hZΦ, hZ0U⟩]
  rw [mpo_edgeMPU_conj_piKronecker h2N ed hUQ0 hUQ1 hZlaws.1 hZlaws.2.1 hZlaws.2.2.1 hZlaws.2.2.2
    hΦU]
  by_cases hq : g.toAdd.2 = 0
  · let hed1 : EdgeMPUData m :=
      { ed with Φ := 1, hΦU := by simp, hC0 := by simp, hC1 := by simp }
    have hgate1 : edgeGate2 ed.Q₀ ed.Q₁ 1 = 1 := by
      ext σ τ; have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [edgeGate2, Matrix.sum_apply, Fin.sum_univ_two, Matrix.piKronecker_apply,
        Fin.prod_univ_two, ite_true, h10, ite_false, Matrix.one_apply]
      by_cases h1 : σ 1 = τ 1
      · simp only [h1, ite_true, mul_one, ← Matrix.add_apply, ed.hsum, Matrix.one_apply]
        by_cases h0 : σ 0 = τ 0 <;> simp [h0, h1, funext_iff, Fin.forall_fin_two]
      · simp [h1, funext_iff, Fin.forall_fin_two]
    have hmpo1 : mpo (edgeMPU ed.Q₀ ed.Q₁ eZ) N = 1 := by
      rw [show eZ = 1 by simp [eZ, hq], mpo_edgeMPU_eq_prod_edgeGate2 h2N hed1]
      have hall (k : Fin N) : placeAlong (X := fun _ : Fin N ↦ Fin m) (ringWindow h2N k)
          (edgeGate2 hed1.Q₀ hed1.Q₁ hed1.Φ) = 1 := by
        change placeAlong (X := fun _ : Fin N ↦ Fin m) (ringWindow h2N k)
          (edgeGate2 ed.Q₀ ed.Q₁ 1) = 1; rw [hgate1, placeAlong_one]
      simp [hall]
    rw [hmpo1, Matrix.one_mul]; ext σ τ; rw [mpo_apply_eq_sum_cyclic, Matrix.piKronecker_apply]
    have hbd : combinedFamily.bondDim g = 1 := by simp [combinedFamily_bondDim_eq, hq]
    change (∑ l : Fin N → Fin (combinedFamily.bondDim g), _) = _
    rw [Fintype.sum_eq_single (fun _ ↦ (⟨0, by omega⟩ : Fin (combinedFamily.bondDim g)))
      fun l hl ↦ (hl (funext fun k ↦ Fin.ext (by have := (l k).isLt; omega))).elim]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [extFamily, extMat, hq]
  · have hbd : combinedFamily.bondDim g = 2 := by simp [combinedFamily_bondDim_eq, hq]
    ext σ τ; rw [Matrix.mul_apply, mpo_apply_eq_sum_cyclic]
    have hmul_sum : (∑ ν : Fin N → Fin m, mpo (edgeMPU ed.Q₀ ed.Q₁ eZ) N σ ν *
          Matrix.piKronecker (fun _ ↦ (U g).val) ν τ) =
        ∑ l : Fin N → Fin 2, ∏ k : Fin N,
          (((if l k = 0 then 1 else eZ) * (if l (k + 1) = 0 then ed.Q₀ else ed.Q₁)) *
            (U g).val) (σ k) (τ k) := by
      simp_rw [mpo_apply_eq_sum_cyclic, Matrix.piKronecker_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [← Finset.prod_mul_distrib]
      refine (Fintype.prod_sum fun k a ↦
        edgeMPU ed.Q₀ ed.Q₁ eZ (σ k, a) (l k) (l (k + 1)) * (U g).val a (τ k)).symm.trans ?_
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ ↦ by rw [edgeMPU_apply]
    rw [hmul_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin N)) (finCongr hbd)) _ _ fun l ↦
      Finset.prod_congr rfl fun k _ ↦ ?_
    have hswap (a b : Fin 2) :
        ((if a = 0 then 1 else eZ) * (if b = 0 then ed.Q₀ else ed.Q₁)) * (U g).val =
        (if a = 0 then 1 else eZ) * (U g).val * (if b = 0 then ed.Q₀ else ed.Q₁) := by
      fin_cases b <;> simp [Matrix.mul_assoc, hUQ0, hUQ1]
    simp only [extFamily, Matrix.of_apply, extMat, hq, ite_false, Equiv.arrowCongr_apply,
      Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
    rw [hswap]; simp only [eZ, hq, ite_false, Fin.ext_iff, Fin.val_zero]; rfl

private def labelEntry (p q a b : Fin 2) (l r : Fin (czBondDim q)) : ℚ :=
  combinedLabelRational p q a b l r
private lemma labelEntry_eq : ∀ (p q a b : Fin 2) (l r : Fin (czBondDim q)),
    labelEntry p q a b l r = if a = b then
        (if q = 0 then 1 else
          (if l.val = 0 then 1 else (-1) ^ b.val) * (if r.val = b.val then 1 else 0)) *
        (if p = 0 then 1 else (-1) ^ b.val)
      else 0 := by decide +kernel

private lemma combinedFamily_tensor_entry (g : Multiplicative (ZMod 2 × ZMod 2)) (a b : Fin 2)
    (l r : Fin (combinedFamily.bondDim g)) :
    combinedFamily.tensor g (a, b) l r =
      if a = b then
        (if g.toAdd.2 = 0 then 1 else
          (if l.val = 0 then 1 else zSign b) * (if r.val = b.val then 1 else 0)) *
        (if g.toAdd.1 = 0 then 1 else zSign b)
      else 0 := by
  rw [← congrFun (congrFun (complexOfRing_combinedRationalTensor g a b) l) r]
  refine (congrArg (Rat.cast : ℚ → ℂ)
    (labelEntry_eq g.toAdd.1 g.toAdd.2 a b l r)).trans ?_
  simp only [zSign, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_zero]
  rfl

private lemma submatrix_prod_finCongr_refl {a b c : ℕ} (M : Matrix (Fin c) (Fin (a * b)) ℂ) :
    M = M.submatrix (finCongr rfl) (finProdFinEquiv.symm.trans
      (((finCongr rfl).prodCongr (finCongr rfl)).trans finProdFinEquiv)) := by
  ext i j; simp [Matrix.submatrix_apply]

private lemma sum_smul_matrix_apply {α : Type*} [Fintype α] {n : ℕ} (c : α → ℂ)
    (M : α → Matrix (Fin n) (Fin n) ℂ) (l r : Fin n) :
    (∑ k, c k • M k) l r = ∑ k, c k * M k l r := by simp [Matrix.sum_apply]

/-- Each branch `E_a * (blockTint L₀ * blockKronFin L₀ ancEmbed)` (`a ∈ {1, 2}`) is an
MPO-intertwining embedding of `groupFamilyBlockFin combinedFamily L₀` into `extFamily`
(`arXiv:2404.15883`, §6.3). -/
theorem isMPOIntertwiningEmbedding_extFamily {m L₀ : ℕ} (hL₀ : 0 < L₀)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val)
    (E0 : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ) (hE0 : E0 = E₁ ∨ E0 = E₂) :
    IsMPOIntertwiningEmbedding (groupFamilyBlockFin combinedFamily L₀)
      (fusionDataBlockFin combinedFusionData L₀) (extFamily hL₀ E₁ E₂ U)
      (extFusionData hL₀ hE₁ hE₂ horth U hCov₁ hCov₂)
      (E0 * (blockTint L₀ * blockKronFin L₀ ancEmbed)) := by
  let Eblk : Matrix (Fin (4 ^ L₀)) (Fin (2 ^ L₀)) ℂ :=
    blockTint L₀ * blockKronFin L₀ ancEmbed
  have hE0_iso : E0ᴴ * E0 = 1 := by rcases hE0 with rfl | rfl <;> assumption
  have hE0_cov (g) : (U g).val * E0 = E0 * (onsiteZ2SqBlock L₀ g).val := by
    rcases hE0 with rfl | rfl <;> [exact hCov₁ g; exact hCov₂ g]
  have hE0_ext (X : Matrix (Fin (4 ^ L₀)) (Fin (4 ^ L₀)) ℂ) (c : ℂ) :
      extOp E₁ E₂ X c * E0 = E0 * X := by
    rcases hE0 with rfl | rfl <;>
      [exact (extOp_mul_emb hE₁ hE₂ horth X c).1; exact (extOp_mul_emb hE₁ hE₂ horth X c).2]
  have hIso : (E0 * Eblk)ᴴ * (E0 * Eblk) = 1 := by
    have hEblk_iso : Eblkᴴ * Eblk = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (blockTint L₀)ᴴ,
        blockTint_isometry, Matrix.one_mul, blockKronFin, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv _ _ _ _ _,
        Matrix.piKronecker_const_isometry _ ancEmbed_isometry L₀,
        Matrix.submatrix_one_equiv]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E0ᴴ, hE0_iso,
      Matrix.one_mul, hEblk_iso]
  refine ⟨hIso, rfl, fun g i j ↦ ?_, fun g h ↦
    submatrix_prod_finCongr_refl (combinedFusionData.V g h)⟩
  have hcomb_entry (j' : Fin (2 ^ L₀)) (l r : Fin (combinedFamily.bondDim g)) :
      (groupFamilyBlockFin combinedFamily L₀).tensor g (j', j) l r =
        if j' = j then
          (if g.toAdd.2 = 0 then 1 else
            (if l.val = 0 then 1 else zSign ((blockFinEquiv 2 L₀).symm j ⟨0, hL₀⟩)) *
            (if r.val = ((blockFinEquiv 2 L₀).symm j ⟨L₀ - 1, by omega⟩).val
              then 1 else 0)) *
          (∏ t : Fin L₀, if g.toAdd.1 = 0 then 1 else zSign ((blockFinEquiv 2 L₀).symm j t)) *
          (∏ t : Fin L₀, if ht : 0 < t.val then
            (if g.toAdd.2 = 0 then 1 else
              czSign ((blockFinEquiv 2 L₀).symm j ⟨t.val - 1, by omega⟩)
                ((blockFinEquiv 2 L₀).symm j t)) else 1)
        else 0 := by
    have hcz (a b : Fin 2) : (if a.val = 0 then (1 : ℂ) else zSign b) = czSign a b := by
      fin_cases a <;> fin_cases b <;> simp [czSign, zSign]
    have hstep : ∀ (k : ℕ) (hk : 0 < k) (s t : Fin k → Fin 2)
        (l r : Fin (combinedFamily.bondDim g)),
        (Kraus.evalWord (combinedFamily.tensor g) (List.ofFn fun u ↦ (s u, t u))) l r =
          if s = t then
            (if g.toAdd.2 = 0 then 1 else
              (if l.val = 0 then 1 else zSign (t ⟨0, hk⟩)) *
              (if r.val = (t ⟨k - 1, by omega⟩).val then 1 else 0)) *
            (∏ u : Fin k, if g.toAdd.1 = 0 then 1 else zSign (t u)) *
            (∏ u : Fin k, if hu : 0 < u.val then
              (if g.toAdd.2 = 0 then 1 else czSign (t ⟨u.val - 1, by omega⟩) (t u)) else 1)
          else 0 := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro hk s t l r; cases k with
        | zero =>
          simp only [List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil,
            Matrix.mul_one, combinedFamily_tensor_entry]
          by_cases hst : s = t
          · subst hst; simp
          · have hne0 : s 0 ≠ t 0 := fun h0 ↦
              hst (funext fun u ↦ by rw [Fin.eq_zero u]; exact h0)
            simp [hst, hne0]
        | succ k' =>
          rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append, Kraus.evalWord_cons,
            Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_apply]
          simp_rw [ih (Nat.succ_pos k') (fun u ↦ s u.castSucc) (fun u ↦ t u.castSucc) l,
            combinedFamily_tensor_entry]
          by_cases hst : s = t
          · subst hst; simp only [ite_true]
            by_cases hq : g.toAdd.2 = 0
            · have hbd : combinedFamily.bondDim g = 1 := by simp [combinedFamily_bondDim_eq, hq]
              rw [Fintype.sum_eq_single ⟨0, by omega⟩ fun c hc ↦
                (hc (Fin.ext (by omega))).elim]
              simp only [hq, ite_true, one_mul, dite_eq_ite, ite_self, Finset.prod_const_one,
                mul_one, Fin.prod_univ_castSucc]
            · have hbd : combinedFamily.bondDim g = 2 := by simp [combinedFamily_bondDim_eq, hq]
              let m₀ : Fin (combinedFamily.bondDim g) :=
                ⟨(s ⟨k', by omega⟩).val, by omega⟩
              rw [Fintype.sum_eq_single m₀ fun c hc ↦ by
                simp [hq, show c.val ≠ (s ⟨k', by omega⟩).val from fun h ↦ hc (Fin.ext h)]]
              have hprod : (∏ u : Fin (k' + 1), if hu : 0 < u.val then
                  czSign (s (⟨u.val - 1, by omega⟩ : Fin (k' + 1)).castSucc) (s u.castSucc)
                  else 1) =
                ∏ u : Fin (k' + 1), if hu : 0 < u.castSucc.val then
                  czSign (s ⟨u.castSucc.val - 1, by omega⟩) (s u.castSucc) else 1 :=
                Finset.prod_congr rfl fun _ _ ↦ rfl
              have hlast : (⟨k' + 1, by omega⟩ : Fin (k' + 2)) = Fin.last (k' + 1) := rfl
              simp only [hq, ite_false, Fin.prod_univ_castSucc, Fin.val_last, Nat.add_sub_cancel,
                show m₀.val = (s ⟨k', by omega⟩).val from rfl, hcz, Nat.succ_pos, dite_true,
                show (⟨k', by omega⟩ : Fin (k' + 1)).castSucc = ⟨k', by omega⟩ from rfl,
                show (⟨0, Nat.succ_pos k'⟩ : Fin (k' + 1)).castSucc = ⟨0, hk⟩ from rfl,
                hlast, hprod, ite_true, mul_one]
              ring
          · simp only [hst, ite_false]
            by_cases hinit : (fun u : Fin (k' + 1) ↦ s u.castSucc) = fun u ↦ t u.castSucc
            · have hlast : s (Fin.last (k' + 1)) ≠ t (Fin.last (k' + 1)) := fun hl ↦
                hst (funext fun u ↦ Fin.lastCases hl (fun v ↦ congrFun hinit v) u)
              simp [hlast]
            · simp [hinit]
    simpa only [groupFamilyBlockFin, Kraus.reindexPhysical, Equiv.prodCongr_apply, Prod.map_apply,
      MPOTensor.blockOp_apply_eq_evalWord, ← kraus_evalWord_ofFn_pair,
      (blockFinEquiv 2 L₀).symm.injective.eq_iff] using
      hstep L₀ hL₀ ((blockFinEquiv 2 L₀).symm j') ((blockFinEquiv 2 L₀).symm j) l r
  have hEq (l r : Fin (combinedFamily.bondDim g)) :
      (∑ k, (E0 * Eblk) k j • (extFamily hL₀ E₁ E₂ U).tensor g (i, k)) l r =
      (∑ j', (E0 * Eblk) i j' •
        (groupFamilyBlockFin combinedFamily L₀).tensor g (j', j)) l r := by
    rw [sum_smul_matrix_apply (fun k ↦ (E0 * Eblk) k j)
        (fun k ↦ (extFamily hL₀ E₁ E₂ U).tensor g (i, k)) l r,
      sum_smul_matrix_apply (fun j' ↦ (E0 * Eblk) i j')
        (fun j' ↦ (groupFamilyBlockFin combinedFamily L₀).tensor g (j', j)) l r,
      Fintype.sum_eq_single j fun j' hj' ↦ by simp [hcomb_entry j' l r, hj']]
    obtain ⟨_, _, ⟨y₀, hEblk_val'⟩, _⟩ :=
      block_combined_intertwine_entry hL₀ g ⟨0, by positivity⟩ j
    obtain ⟨hU_blk, hQ_blk, _, _⟩ := block_combined_intertwine_entry hL₀ g y₀ j
    have hEblk_val (k : Fin (4 ^ L₀)) : Eblk k j = if k = y₀ then 1 else 0 := hEblk_val' k
    have hEblk_y0 : Eblk y₀ j = 1 := by simp [hEblk_val]
    have hEblk_ne : (blockTint L₀ * blockKronFin L₀ ancEmbed) y₀ j ≠ 0 := by
      simp [hEblk_val' y₀]
    have hLHS : (∑ k, (E0 * Eblk) k j * (extFamily hL₀ E₁ E₂ U).tensor g (i, k) l r) =
        (extMat hL₀ E₁ E₂ U g l r * E0 * Eblk) i j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [extFamily, mul_comm]
    rw [hLHS, hcomb_entry j l r, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      show (E0 * Eblk) i j = E0 i y₀ by
        rw [Matrix.mul_apply, Fintype.sum_eq_single y₀ fun w hw ↦ by simp [hEblk_val w, hw]]
        simp [hEblk_y0]]
    by_cases hq : g.toAdd.2 = 0
    · have hmat : extMat hL₀ E₁ E₂ U g l r * E0 * Eblk =
          E0 * ((onsiteZ2SqBlock L₀ g).val * Eblk) := by
        simp [extMat, hq, hE0_cov g, Matrix.mul_assoc]
      rw [hmat, Matrix.mul_apply, Fintype.sum_eq_single y₀ fun w hw ↦ by
        rw [Matrix.mul_apply, Fintype.sum_eq_single y₀ fun u hu ↦ by simp [hEblk_val u, hu]]
        simp [(block_combined_intertwine_entry hL₀ g w j).1 y₀ hEblk_ne, hw]]
      rw [Matrix.mul_apply, Fintype.sum_eq_single y₀ fun u hu ↦ by simp [hEblk_val u, hu],
        hEblk_y0, mul_one, hU_blk y₀ hEblk_ne]
      simp [hq]
    · have hbd : combinedFamily.bondDim g = 2 := by simp [combinedFamily_bondDim_eq, hq]
      have hmat : extMat hL₀ E₁ E₂ U g l r * E0 * Eblk =
          E0 * (((if l.val = 0 then 1 else blockZ₀ hL₀) * (onsiteZ2SqBlock L₀ g).val *
            (if r.val = 0 then blockQ₀ hL₀ else blockQ₁ hL₀)) * Eblk) := by
        simp only [extMat, hq, ite_false]
        have hQ : (if r.val = 0 then extOp E₁ E₂ (blockQ₀ hL₀) 1
            else extOp E₁ E₂ (blockQ₁ hL₀) 0) * E0 =
            E0 * (if r.val = 0 then blockQ₀ hL₀ else blockQ₁ hL₀) := by
          by_cases hr0 : r.val = 0 <;> simp [hr0, hE0_ext]
        have hZ : (if l.val = 0 then 1 else extOp E₁ E₂ (blockZ₀ hL₀) 1) * E0 =
            E0 * (if l.val = 0 then 1 else blockZ₀ hL₀) := by
          by_cases hl0 : l.val = 0 <;> simp [hl0, hE0_ext]
        rw [Matrix.mul_assoc _ _ E0, hQ, ← Matrix.mul_assoc _ E0, Matrix.mul_assoc _ (U g).val E0,
          hE0_cov g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ]
        simp only [Matrix.mul_assoc]; rfl
      have hdiag (w : Fin (4 ^ L₀)) :
          (((if l.val = 0 then 1 else blockZ₀ hL₀) * (onsiteZ2SqBlock L₀ g).val *
            (if r.val = 0 then blockQ₀ hL₀ else blockQ₁ hL₀)) * Eblk) w j =
          if w = y₀ then (if l.val = 0 then 1 else (blockZ₀ hL₀) y₀ y₀) *
            (onsiteZ2SqBlock L₀ g).val y₀ y₀ *
            (if r.val = 0 then (blockQ₀ hL₀) y₀ y₀ else (blockQ₁ hL₀) y₀ y₀)
          else 0 := by
        have hd1 : (if l.val = 0 then (1 : Matrix _ _ ℂ) else blockZ₀ hL₀) =
            Matrix.diagonal fun x ↦ if l.val = 0 then 1 else (blockZ₀ hL₀) x x := by
          by_cases hl0 : l.val = 0 <;> ext a b <;>
            simp [hl0, blockZ₀, Matrix.one_apply, Matrix.diagonal_apply]
        have hd3 : (if r.val = 0 then blockQ₀ hL₀ else blockQ₁ hL₀) =
            Matrix.diagonal fun x ↦
              if r.val = 0 then (blockQ₀ hL₀) x x else (blockQ₁ hL₀) x x := by
          by_cases hr0 : r.val = 0 <;> ext a b <;>
            simp [hr0, blockQ₀, blockQ₁, Matrix.diagonal_apply]
        rw [Matrix.mul_apply, Fintype.sum_eq_single y₀ fun u hu ↦ by simp [hEblk_val u, hu],
          hEblk_y0, mul_one, hd1, hd3, Matrix.mul_diagonal, Matrix.diagonal_mul]
        by_cases hwy : w = y₀
        · subst hwy; simp
        · simp [(block_combined_intertwine_entry hL₀ g w j).1 y₀ hEblk_ne, hwy]
      rw [hmat, Matrix.mul_apply, Fintype.sum_eq_single y₀ fun w hw ↦ by
        rw [hdiag w, ite_eq_right_iff.mpr fun h ↦ (hw h).elim, mul_zero],
        hdiag y₀, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        hU_blk y₀ hEblk_ne, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      obtain ⟨hQ0_y, hQ1_y, hZ0_y⟩ := hQ_blk y₀ hEblk_ne
      have hr_bit :
          (if r.val = 0 then (blockQ₀ hL₀) y₀ y₀ else (blockQ₁ hL₀) y₀ y₀) =
          if r.val = ((blockFinEquiv 2 L₀).symm j ⟨L₀ - 1, by omega⟩).val
          then 1 else 0 := by
        rw [hQ0_y, hQ1_y]; generalize (blockFinEquiv 2 L₀).symm j ⟨L₀ - 1, by omega⟩ = b
        rcases (show r.val = 0 ∨ r.val = 1 by omega) with hr | hr <;> fin_cases b <;> simp [hr]
      rw [hZ0_y, hr_bit]; simp only [hq, ite_false]; ring
  ext a b; exact hEq a b

/-- `extFamily` is a normal `ℤ₂ × ℤ₂` MPO representation on `Fin m` (`arXiv:2404.15883`,
§6.3). -/
theorem extFamily_isNormalRepresentation {m L₀ : ℕ} (hL₀ : 0 < L₀)
    {E₁ E₂ : Matrix (Fin m) (Fin (4 ^ L₀)) ℂ}
    (hE₁ : E₁ᴴ * E₁ = 1) (hE₂ : E₂ᴴ * E₂ = 1) (horth : E₁ᴴ * E₂ = 0)
    (U : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin m) ℂ)
    (hCov₁ : ∀ g, (U g).val * E₁ = E₁ * (onsiteZ2SqBlock L₀ g).val)
    (hCov₂ : ∀ g, (U g).val * E₂ = E₂ * (onsiteZ2SqBlock L₀ g).val) :
    (extFamily hL₀ E₁ E₂ U).IsNormalRepresentation where
  isNormal g := isMPOIntertwiningEmbedding_isNormal
    (isMPOIntertwiningEmbedding_extFamily hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ E₁
      (Or.inl rfl)) g
    ((isNormalRepresentation_blockFin combinedFamily_isNormalRepresentation hL₀).isNormal g)
  operator_mul g h N hN := by
    have : NeZero N := ⟨hN.ne'⟩
    have hU_mul : (U g).val * (U h).val = (U (g * h)).val := by rw [map_mul]; rfl
    by_cases h2N : 2 ≤ N
    · let ed := extEdgeData hL₀ hE₁ hE₂ horth
      rw [mpo_extFamily_eq_conj hL₀ h2N hE₁ hE₂ horth U hCov₁ hCov₂ g,
        mpo_extFamily_eq_conj hL₀ h2N hE₁ hE₂ horth U hCov₁ hCov₂ h,
        mpo_extFamily_eq_conj hL₀ h2N hE₁ hE₂ horth U hCov₁ hCov₂ (g * h)]
      have hUL : (mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N)ᴴ *
          mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (mpo_edgeMPU_mem_unitaryGroup h2N ed)
      let M := mpo (edgeMPU ed.Q₀ ed.Q₁ ed.Φ) N
      change (M * _ * Mᴴ) * (M * _ * Mᴴ) = M * _ * Mᴴ
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Mᴴ M, hUL, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.piKronecker _), Matrix.piKronecker_mul]
      congr 3; funext _; exact hU_mul
    · obtain rfl : N = 1 := by omega
      let eQ₀ := extOp E₁ E₂ (blockQ₀ hL₀) 1
      let eQ₁ := extOp E₁ E₂ (blockQ₁ hL₀) 0
      let eZ₀ := extOp E₁ E₂ (blockZ₀ hL₀) 1; let W₁ := eQ₀ + eZ₀ * eQ₁
      let hed := extEdgeData hL₀ hE₁ hE₂ horth
      have hQ00 : eQ₀ * eQ₀ = eQ₀ := hed.hQ0; have hQ11 : eQ₁ * eQ₁ = eQ₁ := hed.hQ1
      have hQ01 : eQ₀ * eQ₁ = 0 := hed.hQ01; have hQ10 : eQ₁ * eQ₀ = 0 := hed.hQ10
      have hQsum : eQ₀ + eQ₁ = 1 := hed.hsum
      have hW_comm (k : Multiplicative (ZMod 2 × ZMod 2)) : W₁ * (U k).val = (U k).val * W₁ := by
        obtain ⟨_, _, _, _, _, hQ0U, hQ1U, hZ0U, _⟩ :=
          extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ k
        change (eQ₀ + eZ₀ * eQ₁) * (U k).val = (U k).val * (eQ₀ + eZ₀ * eQ₁)
        rw [Matrix.add_mul, Matrix.mul_add, hQ0U, Matrix.mul_assoc, hQ1U,
          ← Matrix.mul_assoc, hZ0U, Matrix.mul_assoc]
      have hWsq : W₁ * W₁ = 1 := by
        obtain ⟨_, hZsq', hZQ0', hZQ1', _, _, _, _, _⟩ :=
          extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ 1
        have hZsq : eZ₀ * eZ₀ = 1 := hZsq'
        have hZQ0 : eZ₀ * eQ₀ = eQ₀ * eZ₀ := hZQ0'
        have hZQ1 : eZ₀ * eQ₁ = eQ₁ * eZ₀ := hZQ1'
        have h01 : eQ₀ * (eZ₀ * eQ₁) = 0 := by
          rw [← Matrix.mul_assoc, ← hZQ0, Matrix.mul_assoc, hQ01, Matrix.mul_zero]
        change (eQ₀ + eZ₀ * eQ₁) * (eQ₀ + eZ₀ * eQ₁) = 1
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQ00, h01, Matrix.mul_assoc eZ₀,
          hQ10, Matrix.mul_zero,
          show (eZ₀ * eQ₁) * (eZ₀ * eQ₁) = eQ₁ by
            rw [Matrix.mul_assoc eZ₀, ← Matrix.mul_assoc eQ₁, ← hZQ1, ← Matrix.mul_assoc,
              ← Matrix.mul_assoc eZ₀ eZ₀, hZsq, Matrix.one_mul, hQ11],
          add_zero, zero_add, hQsum]
      have hm1 (k : Multiplicative (ZMod 2 × ZMod 2)) :
          mpo ((extFamily hL₀ E₁ E₂ U).tensor k) 1 =
            ((if k.toAdd.2 = 0 then 1 else W₁) * (U k).val).submatrix
              (Equiv.funUnique (Fin 1) (Fin m)) (Equiv.funUnique (Fin 1) (Fin m)) := by
        ext σ τ; rw [mpo_apply_eq_sum_cyclic, Matrix.submatrix_apply]
        by_cases hq : k.toAdd.2 = 0
        · have hbd : combinedFamily.bondDim k = 1 := by simp [combinedFamily_bondDim_eq, hq]
          change (∑ l : Fin 1 → Fin (combinedFamily.bondDim k), _) = _
          rw [Fintype.sum_eq_single (fun _ ↦ (⟨0, by omega⟩ : Fin (combinedFamily.bondDim k)))
            fun l hl ↦ (hl (funext fun x ↦ Fin.ext (by have := (l x).isLt; omega))).elim]
          simp [extFamily, extMat, hq]
        · have hbd : combinedFamily.bondDim k = 2 := by simp [combinedFamily_bondDim_eq, hq]
          obtain ⟨_, _, _, _, _, hQ0U', hQ1U', _, _⟩ :=
            extCommLaws hL₀ hE₁ hE₂ horth U hCov₁ hCov₂ k
          have hQ0U : eQ₀ * (U k).val = (U k).val * eQ₀ := hQ0U'
          have hQ1U : eQ₁ * (U k).val = (U k).val * eQ₁ := hQ1U'
          change (∑ l : Fin 1 → Fin (combinedFamily.bondDim k), _) = _
          refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (combinedFamily.bondDim k)))
            _ (fun a ↦ extMat hL₀ E₁ E₂ U k a a (σ 0) (τ 0)) fun l ↦ by
              simp [extFamily]).trans ?_
          rw [Fintype.sum_eq_add (⟨0, by omega⟩ : Fin (combinedFamily.bondDim k))
            (⟨1, by omega⟩ : Fin (combinedFamily.bondDim k)) (by simp) fun a ⟨h0, h1⟩ ↦ by
              exfalso; have := a.isLt; rw [ne_eq, Fin.ext_iff] at h0 h1
              dsimp only at h0 h1; omega]
          simp only [extMat, hq, ite_false, ite_true, Matrix.one_mul, Nat.one_ne_zero]
          exact congrFun (congrFun (by
            change (U k).val * eQ₀ + eZ₀ * (U k).val * eQ₁ = (eQ₀ + eZ₀ * eQ₁) * (U k).val
            rw [Matrix.add_mul, hQ0U, Matrix.mul_assoc eZ₀ eQ₁, hQ1U,
              ← Matrix.mul_assoc eZ₀] :
            (U k).val * eQ₀ + eZ₀ * (U k).val * eQ₁ = W₁ * (U k).val) (σ 0)) (τ 0)
      rw [hm1 g, hm1 h, hm1 (g * h), Matrix.submatrix_mul_equiv]; congr 1
      have hne1 : (1 : ZMod 2) ≠ 0 := by decide
      have hgh : (g * h).toAdd.2 = g.toAdd.2 + h.toAdd.2 := rfl
      rcases zmod2_eq_zero_or_one g.toAdd.2 with hg | hg <;>
        rcases zmod2_eq_zero_or_one h.toAdd.2 with hh | hh
      · simp only [hg, hh, hgh, add_zero, ite_true, Matrix.one_mul, hU_mul]
      · simp only [hg, hh, hgh, zero_add, ite_true, hne1, ite_false, Matrix.one_mul]
        rw [← Matrix.mul_assoc, ← hW_comm g, Matrix.mul_assoc, hU_mul]
      · simp only [hg, hh, hgh, add_zero, ite_true, hne1, ite_false, Matrix.one_mul,
          Matrix.mul_assoc, hU_mul]
      · have hgh0 : (g * h).toAdd.2 = 0 := by rw [hgh, hg, hh]; decide
        simp only [hg, hh, hgh0, ite_true, hne1, ite_false, Matrix.one_mul]
        rw [Matrix.mul_assoc W₁ (U g).val, ← Matrix.mul_assoc (U g).val W₁, ← hW_comm g,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc W₁ W₁, hWsq, Matrix.one_mul, hU_mul]
end ControlledZGauging
