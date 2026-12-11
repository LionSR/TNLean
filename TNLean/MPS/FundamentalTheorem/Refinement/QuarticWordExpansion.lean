/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Refinement.MultiThreeBlockRootRank

/-!
# Symmetric word expansion for matrix subspaces

Introduces the symmetric `p`-fold word expansion `Matrix.wordExpand` and the blockwise expansion
property `Matrix.HasWordExpansion`, which eliminates the simultaneous-unit obstruction between
blocks of different periods (`q = 2` vs `q = 3`) in multi-block lifting for
de las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, Theorem 4.1, lines 715--818:

1. `Matrix.wordExpand` and `Matrix.HasWordExpansion`: algebra-equivalence invariance
   (`hasWordExpansion_of_algEquiv`, `conjByMat`), transpose duality
   (`hasWordExpansion_iff_transpose`), and the finite-period unit criterion
   (`hasWordExpansion_of_unit_mem_pow`).
2. Irreducibility lemmas (`isIrreducible_iff_transpose`, `isIrreducible_map_conjByMat`,
   `no_right_ker_of_irreducible`, `no_left_ker_of_irreducible`) and the immediate
   `HasWordExpansion` proofs for all irreducible subspaces of dimension `d ≤ 3`
   (`hasWordExpansion_of_irreducible_le_three`) as well as all `(d - 1, 1)`-compressed irreducible
   subspaces for `d ≥ 3` (`hasWordExpansion_of_compressed_pred_one`).

**Scope restriction (word expansion for `d ≤ 3` and `(d - 1, 1)`-compressed):**
Supplies the general `HasWordExpansion` framework plus the `d ≤ 3` and `(d - 1, 1)` branches
feeding the unconditional `D = 4` and multi-4-block Theorem 4.1 proofs; see
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

open Module (finrank)
open Submodule (finrank_mono mem_map_of_mem mul_mem_mul)
open LinearMap (ker range mem_ker)
open scoped Matrix BigOperators

namespace Matrix

/-- The `p`-fold symmetric word expansion `⨆ a : Fin p, S ^ a * K * S ^ (p - 1 - a)` of a
subspace `K` inside a complex algebra `R` relative to `S`. -/
def wordExpand {R : Type*} [Ring R] [Algebra ℂ R]
    (S K : Submodule ℂ R) (p : ℕ) : Submodule ℂ R :=
  ⨆ a : Fin p, S ^ (a : ℕ) * K * S ^ (p - 1 - (a : ℕ))

/-- A matrix subspace `S₀ ⊆ M_d(ℂ)` satisfies symmetric word expansion if every subspace
`K ≤ S₀` satisfies `dim K ≤ dim (wordExpand S₀ K p)` for every positive power `p > 0`. -/
def HasWordExpansion {d : ℕ} (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ K ≤ S₀, finrank ℂ K ≤ finrank ℂ (wordExpand S₀ K p)

/-- For `p > 0`, `wordExpand S S p` coincides with the submodule power `S ^ p`. -/
theorem wordExpand_self_eq_pow {R : Type*} [Ring R] [Algebra ℂ R]
    (S : Submodule ℂ R) {p : ℕ} (hp : 0 < p) : wordExpand S S p = S ^ p := by
  have hTerm (a : Fin p) : S ^ (a : ℕ) * S * S ^ (p - 1 - (a : ℕ)) = S ^ p := by
    by_cases h0 : p - 1 - (a : ℕ) = 0
    · rw [h0, pow_zero, Submodule.mul_one, ← Submodule.pow_succ]; congr 1; omega
    · rw [← Submodule.pow_succ, ← Submodule.pow_add S h0]; congr 1; omega
  refine le_antisymm (iSup_le fun a => (hTerm a).le) ?_
  exact (hTerm ⟨0, hp⟩).symm.le.trans (le_iSup (fun a : Fin p =>
    S ^ (a : ℕ) * S * S ^ (p - 1 - (a : ℕ))) ⟨0, hp⟩)

/-- `wordExpand S K 1 = K`. -/
theorem wordExpand_one {R : Type*} [Ring R] [Algebra ℂ R] (S K : Submodule ℂ R) :
    wordExpand S K 1 = K := by
  unfold wordExpand
  refine le_antisymm (iSup_le fun a => ?_) ?_
  · fin_cases a; simp
  · refine le_trans ?_ (le_iSup (fun a : Fin 1 =>
      S ^ (a : ℕ) * K * S ^ (1 - 1 - (a : ℕ))) 0)
    simp

/-- `wordExpand S K 2 = S * K + K * S`. -/
theorem wordExpand_two {R : Type*} [Ring R] [Algebra ℂ R] (S K : Submodule ℂ R) :
    wordExpand S K 2 = S * K + K * S := by
  unfold wordExpand
  rw [Submodule.add_eq_sup]
  refine le_antisymm (iSup_le fun a => ?_) (sup_le ?_ ?_)
  · fin_cases a <;> simp
  · refine le_trans ?_ (le_iSup (fun a : Fin 2 =>
      S ^ (a : ℕ) * K * S ^ (2 - 1 - (a : ℕ))) 1)
    simp
  · refine le_trans ?_ (le_iSup (fun a : Fin 2 =>
      S ^ (a : ℕ) * K * S ^ (2 - 1 - (a : ℕ))) 0)
    simp

/-- `wordExpand S K 3 = S ^ 2 * K + S * K * S + K * S ^ 2`. -/
theorem wordExpand_three {R : Type*} [Ring R] [Algebra ℂ R] (S K : Submodule ℂ R) :
    wordExpand S K 3 = S ^ 2 * K + S * K * S + K * S ^ 2 := by
  unfold wordExpand
  rw [Submodule.add_eq_sup, Submodule.add_eq_sup]
  refine le_antisymm (iSup_le fun a => ?_) (sup_le (sup_le ?_ ?_) ?_)
  · match a with
    | ⟨0, _⟩ =>
      change S ^ 0 * K * S ^ 2 ≤ _
      rw [pow_zero, Submodule.one_mul]; exact le_sup_right
    | ⟨1, _⟩ =>
      change S ^ 1 * K * S ^ 1 ≤ _
      rw [pow_one]; exact le_sup_right.trans le_sup_left
    | ⟨2, _⟩ =>
      change S ^ 2 * K * S ^ 0 ≤ _
      rw [pow_zero, Submodule.mul_one]; exact le_sup_left.trans le_sup_left
  · refine le_trans ?_ (le_iSup (fun a : Fin 3 =>
      S ^ (a : ℕ) * K * S ^ (3 - 1 - (a : ℕ))) ⟨2, by decide⟩)
    change S ^ 2 * K ≤ S ^ 2 * K * S ^ 0
    rw [pow_zero, Submodule.mul_one]
  · refine le_trans ?_ (le_iSup (fun a : Fin 3 =>
      S ^ (a : ℕ) * K * S ^ (3 - 1 - (a : ℕ))) ⟨1, by decide⟩)
    change S * K * S ≤ S ^ 1 * K * S ^ 1
    rw [pow_one]
  · refine le_trans ?_ (le_iSup (fun a : Fin 3 =>
      S ^ (a : ℕ) * K * S ^ (3 - 1 - (a : ℕ))) ⟨0, by decide⟩)
    change K * S ^ 2 ≤ S ^ 0 * K * S ^ 2
    rw [pow_zero, Submodule.one_mul]

/-- Every `ℂ`-algebra homomorphism commutes with `wordExpand`. -/
theorem wordExpand_map_algHom {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
    (f : R →ₐ[ℂ] R') (S K : Submodule ℂ R) (p : ℕ) :
    (wordExpand S K p).map f.toLinearMap =
      wordExpand (S.map f.toLinearMap) (K.map f.toLinearMap) p := by
  have hPow (n : ℕ) : (S ^ n).map f.toLinearMap = (S.map f.toLinearMap) ^ n := by
    induction n with
    | zero =>
      ext x; simp only [pow_zero, Submodule.one_eq_span, Submodule.mem_map,
        Submodule.mem_span_singleton]
      exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ =>
          ⟨c, by change f (c • 1) = x at h; rwa [map_smul, map_one] at h⟩,
        fun ⟨c, h⟩ =>
          ⟨c • 1, ⟨c, rfl⟩, by change f (c • 1) = x; rw [map_smul, map_one, h]⟩⟩
    | succ n ih =>
      rw [pow_succ, pow_succ, Submodule.map_mul, ih]
  unfold wordExpand
  rw [Submodule.map_iSup]
  refine iSup_congr fun a => ?_
  rw [Submodule.map_mul, Submodule.map_mul, hPow, hPow]

/-- Similarity `ℂ`-algebra equivalence `M ↦ Pinv * M * P` on `M_d(ℂ)` induced by two-sided inverse
matrices `P * Pinv = 1` and `Pinv * P = 1`. -/
def conjByMat {d : ℕ} (P Pinv : Matrix (Fin d) (Fin d) ℂ)
    (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) :
    Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  AlgEquiv.ofLinearEquiv
    ⟨⟨⟨fun M => Pinv * M * P, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩,
     fun M => P * M * Pinv,
     fun M => by
       calc P * (Pinv * M * P) * Pinv = (P * Pinv) * M * (P * Pinv) := by simp [Matrix.mul_assoc]
         _ = M := by simp [hPPi],
     fun M => by
       calc Pinv * (P * M * Pinv) * P = (Pinv * P) * M * (Pinv * P) := by simp [Matrix.mul_assoc]
         _ = M := by simp [hPiP]⟩
    (fun A B => by
      calc Pinv * (A * B) * P = Pinv * A * (P * Pinv) * B * P := by simp [hPPi, Matrix.mul_assoc]
        _ = (Pinv * A * P) * (Pinv * B * P) := by simp [Matrix.mul_assoc])

/-- `HasWordExpansion` is invariant under `ℂ`-algebra equivalences (in particular similarity). -/
theorem hasWordExpansion_of_algEquiv {d : ℕ}
    {S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (c : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (h : HasWordExpansion (S₀.map c.toAlgHom.toLinearMap)) :
    HasWordExpansion S₀ := fun p hp K hKS => by
  rw [(Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective K).finrank_eq,
    (Submodule.equivMapOfInjective c.toAlgHom.toLinearMap c.injective
      (wordExpand S₀ K p)).finrank_eq, wordExpand_map_algHom]
  exact h p hp (K.map c.toAlgHom.toLinearMap) (Submodule.map_mono hKS)

private theorem submodule_map_transpose_mul {d : ℕ}
    (A B : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (A * B).map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap =
      B.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap *
      A.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap := by
  let tr := (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap
  have h1 : (A * B).map tr ≤ B.map tr * A.map tr := by
    rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro a ha b hb
    change (a * b)ᵀ ∈ B.map tr * A.map tr
    rw [Matrix.transpose_mul]
    exact mul_mem_mul (mem_map_of_mem hb) (mem_map_of_mem ha)
  have h2 : B.map tr * A.map tr ≤ (A * B).map tr := by
    rw [Submodule.mul_le]
    rintro _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
    exact ⟨a * b, mul_mem_mul ha hb, Matrix.transpose_mul a b⟩
  exact le_antisymm h1 h2

private theorem submodule_map_transpose_pow {d : ℕ}
    (S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    ∀ n : ℕ, (S ^ n).map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap =
      (S.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap) ^ n
  | 0 => by
    ext x; simp only [pow_zero, Submodule.one_eq_span, Submodule.mem_map,
      Submodule.mem_span_singleton, LinearEquiv.coe_toLinearMap, Matrix.transposeLinearEquiv_apply]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ => ⟨c, by
        change (c • (1 : Matrix (Fin d) (Fin d) ℂ))ᵀ = x at h
        rwa [Matrix.transpose_smul, Matrix.transpose_one] at h⟩,
      fun ⟨c, h⟩ => ⟨c • 1, ⟨c, rfl⟩, by
        change (c • (1 : Matrix (Fin d) (Fin d) ℂ))ᵀ = x
        rw [Matrix.transpose_smul, Matrix.transpose_one, h]⟩⟩
  | n + 1 => by
    rw [pow_succ, pow_succ', submodule_map_transpose_mul, submodule_map_transpose_pow S n]

/-- **Transpose duality for `HasWordExpansion`**: `S₀` satisfies symmetric word expansion if
and only if its transpose `S₀ᵀ` does. -/
theorem hasWordExpansion_iff_transpose {d : ℕ}
    (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    HasWordExpansion S₀ ↔
      HasWordExpansion
        (S₀.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap) := by
  let trEquiv := Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ
  have hWE (A B : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) (p : ℕ) :
      (wordExpand A B p).map trEquiv.toLinearMap =
        wordExpand (A.map trEquiv.toLinearMap) (B.map trEquiv.toLinearMap) p := by
    unfold wordExpand; rw [Submodule.map_iSup]
    refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun a => ?_)
    · rw [submodule_map_transpose_mul, submodule_map_transpose_mul, submodule_map_transpose_pow,
        submodule_map_transpose_pow, ← mul_assoc]
      have hidx : p - 1 - (a.rev : ℕ) = (a : ℕ) := by simp [Fin.val_rev]; omega
      have hidx' : (a.rev : ℕ) = p - 1 - (a : ℕ) := by simp [Fin.val_rev]; omega
      rw [← hidx', ← hidx]
      exact le_iSup (fun b : Fin p => (A.map trEquiv.toLinearMap) ^ (b : ℕ) *
        (B.map trEquiv.toLinearMap) * (A.map trEquiv.toLinearMap) ^ (p - 1 - (b : ℕ))) a.rev
    · refine le_trans ?_ (le_iSup (fun b : Fin p =>
        (A ^ (b : ℕ) * B * A ^ (p - 1 - (b : ℕ))).map trEquiv.toLinearMap) a.rev)
      rw [submodule_map_transpose_mul, submodule_map_transpose_mul, submodule_map_transpose_pow,
        submodule_map_transpose_pow, ← mul_assoc]
      have hidx : p - 1 - (a.rev : ℕ) = (a : ℕ) := by simp [Fin.val_rev]; omega
      have hidx' : (a.rev : ℕ) = p - 1 - (a : ℕ) := by simp [Fin.val_rev]; omega
      rw [hidx, hidx']
  have hMapInv (A : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
      (A.map trEquiv.toLinearMap).map trEquiv.toLinearMap = A := by
    ext M; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, trEquiv,
      Matrix.transposeLinearEquiv_apply]
    exact ⟨fun ⟨_, ⟨N, hN, rfl⟩, h⟩ => by simpa [← h] using hN,
      fun hM => ⟨Mᵀ, ⟨M, hM, rfl⟩, Matrix.transpose_transpose M⟩⟩
  constructor
  · intro h p hp K hKS
    let K' := K.map trEquiv.toLinearMap
    have hK'le : K' ≤ S₀ := by
      have := Submodule.map_mono (f := trEquiv.toLinearMap) hKS
      rwa [hMapInv] at this
    have h1 := h p hp K' hK'le
    rw [(Submodule.equivMapOfInjective trEquiv.toLinearMap trEquiv.injective K').finrank_eq,
      (Submodule.equivMapOfInjective trEquiv.toLinearMap trEquiv.injective
        (wordExpand S₀ K' p)).finrank_eq, hWE, hMapInv] at h1
    simpa [K', hMapInv] using h1
  · intro h p hp K hKS
    rw [(Submodule.equivMapOfInjective trEquiv.toLinearMap trEquiv.injective K).finrank_eq,
      (Submodule.equivMapOfInjective trEquiv.toLinearMap trEquiv.injective
        (wordExpand S₀ K p)).finrank_eq, hWE]
    exact h p hp (K.map trEquiv.toLinearMap) (Submodule.map_mono hKS)

/-- **Finite-period unit criterion for `HasWordExpansion`**: if `S₀ ^ q` contains an invertible
matrix (`q > 0`) and `dim K ≤ dim (wordExpand S₀ K m)` holds for all `1 ≤ m ≤ q` and all
`K ≤ S₀`, then `HasWordExpansion S₀` holds for all `p > 0`. -/
theorem hasWordExpansion_of_unit_mem_pow {d q : ℕ} (hq : 0 < q)
    {S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {G : Matrix (Fin d) (Fin d) ℂ} (hG : G ∈ S₀ ^ q) (hGu : IsUnit G)
    (hSmall : ∀ m : ℕ, 0 < m → m ≤ q → ∀ K ≤ S₀, finrank ℂ K ≤ finrank ℂ (wordExpand S₀ K m)) :
    HasWordExpansion S₀ := fun p hp K hKS => by
  let k : ℕ := (p - 1) / q
  let m : ℕ := (p - 1) % q + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_le : m ≤ q := Nat.succ_le_of_lt (Nat.mod_lt _ hq)
  have hp_eq : k * q + m = p := by
    have hdiv := Nat.div_add_mod (p - 1) q
    rw [Nat.mul_comm] at hdiv
    dsimp only [k, m]; omega
  have hGk : G ^ k ∈ S₀ ^ (k * q) := by
    induction k with
    | zero => simp [Submodule.one_eq_span]
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul, Submodule.pow_add S₀ hq.ne']
      exact mul_mem_mul ih hG
  have hGku : IsUnit (G ^ k) := hGu.pow k
  have hMapLe : (wordExpand S₀ K m).map (LinearMap.mulLeft ℂ (G ^ k)) ≤ wordExpand S₀ K p := by
    unfold wordExpand; rw [Submodule.map_iSup]; refine iSup_le fun a => ?_
    rw [Submodule.map_le_iff_le_comap]
    let b : Fin p := ⟨k * q + (a : ℕ), by omega⟩
    refine le_trans ?_ (Submodule.comap_mono (le_iSup (fun j : Fin p =>
      S₀ ^ (j : ℕ) * K * S₀ ^ (p - 1 - (j : ℕ))) b))
    intro X hX
    change G ^ k * X ∈ S₀ ^ (k * q + (a : ℕ)) * K * S₀ ^ (p - 1 - (k * q + (a : ℕ)))
    have hSub : p - 1 - (k * q + (a : ℕ)) = m - 1 - (a : ℕ) := by omega
    rw [hSub]
    have hPowEq : S₀ ^ (k * q) * (S₀ ^ (a : ℕ) * K * S₀ ^ (m - 1 - (a : ℕ))) =
        S₀ ^ (k * q + (a : ℕ)) * K * S₀ ^ (m - 1 - (a : ℕ)) := by
      by_cases ha0 : (a : ℕ) = 0
      · rw [ha0, pow_zero, Submodule.one_mul, add_zero, mul_assoc]
      · rw [← mul_assoc, ← mul_assoc, ← Submodule.pow_add S₀ ha0]
    rw [← hPowEq]
    exact mul_mem_mul hGk hX
  have hInj : Function.Injective (LinearMap.mulLeft ℂ (G ^ k)) := fun _ _ h =>
    hGku.mul_right_injective (by simpa using h)
  exact (hSmall m hm_pos hm_le K hKS).trans <|
    (Submodule.equivMapOfInjective _ hInj (wordExpand S₀ K m)).finrank_eq.le.trans
      (finrank_mono hMapLe)

/-- Every subspace containing an invertible matrix satisfies `HasWordExpansion` (`q = 1`). -/
theorem hasWordExpansion_of_unit_mem {d : ℕ}
    {S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {G : Matrix (Fin d) (Fin d) ℂ} (hG : G ∈ S₀) (hGu : IsUnit G) :
    HasWordExpansion S₀ :=
  hasWordExpansion_of_unit_mem_pow Nat.one_pos (by simpa using hG) hGu fun m hm hle K _ => by
    have hm1 : m = 1 := by omega
    subst hm1; rw [wordExpand_one]

/-- Irreducibility of a matrix subspace is invariant under transpose. -/
theorem isIrreducible_iff_transpose {d : ℕ}
    (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ↔
    (∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S₀.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap,
        ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) := by
  have hOneWay : ∀ (A : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)),
      (∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ A, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ W : Submodule ℂ (Fin d → ℂ),
        (∀ M ∈ A, ∀ v ∈ W, Mᵀ *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ := fun A hIrr W hW => by
    let ann : Submodule ℂ (Fin d → ℂ) :=
      ⟨⟨⟨{x | ∀ y ∈ W, y ⬝ᵥ x = 0},
        fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
        fun _ _ => dotProduct_zero _⟩,
        fun c _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
    have hAnnInv : ∀ M ∈ A, ∀ x ∈ ann, M *ᵥ x ∈ ann := fun M hM x hx y hy => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact hx (Mᵀ *ᵥ y) (hW M hM y hy)
    rcases hIrr ann hAnnInv with hbot | htop
    · refine Or.inr (by_contra fun hne => ?_)
      obtain ⟨φ, hφne, hφker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
      let x : Fin d → ℂ := fun i => φ (Pi.single i 1)
      have hφdot (w : Fin d → ℂ) : w ⬝ᵥ x = φ w := by
        conv_rhs => rw [show w = ∑ i : Fin d, w i • Pi.single i (1 : ℂ) from
          funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]; simp [dotProduct, x, smul_eq_mul]
      have hxAnn : x ∈ ann := fun y hy => by rw [hφdot]; exact mem_ker.mp (hφker hy)
      have hx0 : x = 0 := (Submodule.mem_bot (R := ℂ)).mp (hbot ▸ hxAnn)
      exact hφne <| LinearMap.ext fun w => by simp [← hφdot w, hx0]
    · refine Or.inl ((Submodule.eq_bot_iff _).mpr fun y hy => funext fun i => ?_)
      have hi : Pi.single i (1 : ℂ) ∈ ann := htop ▸ Submodule.mem_top
      simpa [dotProduct_single] using hi y hy
  constructor
  · intro hIrr W hW
    exact hOneWay S₀ hIrr W fun M hM v hv => hW Mᵀ ⟨M, hM, rfl⟩ v hv
  · intro hIrrT W hW
    exact hOneWay (S₀.map (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap) hIrrT W
      (by rintro _ ⟨M, hM, rfl⟩ v hv; simpa using hW M hM v hv)

/-- Irreducibility of a matrix subspace is preserved under similarity `conjByMat`. -/
theorem isIrreducible_map_conjByMat {d : ℕ} {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ U : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ U, M *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (P Pinv : Matrix (Fin d) (Fin d) ℂ) (hPPi : P * Pinv = 1) (hPiP : Pinv * P = 1) :
    ∀ U : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S.map (conjByMat P Pinv hPPi hPiP).toAlgHom.toLinearMap, ∀ v ∈ U, M *ᵥ v ∈ U) →
        U = ⊥ ∨ U = ⊤ := by
  intro U hU
  have hinj : Function.Injective P.mulVecLin := fun _ _ e => by
    simpa [Matrix.mulVec_mulVec, hPiP] using congrArg (Pinv *ᵥ ·) e
  rcases hIrr (U.map P.mulVecLin) (fun M hM _ ⟨v, hv, hEq⟩ =>
      hEq ▸ Submodule.mem_map.mpr ⟨conjByMat P Pinv hPPi hPiP M *ᵥ v,
        hU _ (mem_map_of_mem hM) v hv, by
        change P *ᵥ ((Pinv * M * P) *ᵥ v) = M *ᵥ (P *ᵥ v)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hPPi, Matrix.one_mul]⟩) with h | h
  · exact Or.inl <| (Submodule.eq_bot_iff _).mpr fun v hv => hinj (by
      simpa using (Submodule.mem_bot (R := ℂ)).mp (h ▸ mem_map_of_mem hv))
  · exact Or.inr <| eq_top_iff.mpr fun v _ => by
      obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp
        (h ▸ Submodule.mem_top : P *ᵥ v ∈ U.map P.mulVecLin)
      rwa [← hinj hEq]

/-- An irreducible subspace of `M_d(ℂ)` (`d ≥ 2`) has trivial common right kernel. -/
theorem no_right_ker_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ x : Fin d → ℂ, (∀ M ∈ S, M *ᵥ x = 0) → x = 0 := fun x hx => by_contra fun hx0 => by
  have h1 := finrank_span_singleton (K := ℂ) hx0
  rcases hIrr (ℂ ∙ x) (fun M hM _ hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [Matrix.mulVec_smul, hx M hM, smul_zero]; exact Submodule.zero_mem _) with h | h
  · rw [h] at h1; simp at h1
  · rw [h] at h1; simp [finrank_top] at h1; omega

/-- An irreducible subspace of `M_d(ℂ)` (`d ≥ 2`) has trivial common left kernel. -/
theorem no_left_ker_of_irreducible {d : ℕ} (hd : 2 ≤ d)
    {S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ M ∈ S, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ y : Fin d → ℂ, (∀ M ∈ S, Mᵀ *ᵥ y = 0) → y = 0 := fun y hy =>
  no_right_ker_of_irreducible hd ((isIrreducible_iff_transpose S).mp hIrr) y
    (by rintro _ ⟨M, hM, rfl⟩; exact hy M hM)

/-- Dimension identity for the dot-product annihilator `{x | ∀ y ∈ U, y ⬝ᵥ x = 0}` in `ℂ^d`. -/
theorem finrank_dotProduct_annihilator_add {d : ℕ} (U : Submodule ℂ (Fin d → ℂ)) :
    finrank ℂ (⟨⟨⟨{x : Fin d → ℂ | ∀ y ∈ U, y ⬝ᵥ x = 0},
      fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
      fun _ _ => dotProduct_zero _⟩,
      fun c _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩ : Submodule ℂ (Fin d → ℂ)) +
      finrank ℂ U = d := by
  let ann : Submodule ℂ (Fin d → ℂ) :=
    ⟨⟨⟨{x | ∀ y ∈ U, y ⬝ᵥ x = 0},
      fun ha hb y hy => by rw [dotProduct_add, ha y hy, hb y hy, add_zero]⟩,
      fun _ _ => dotProduct_zero _⟩,
      fun c _ hx y hy => by rw [dotProduct_smul, hx y hy, smul_zero]⟩
  change finrank ℂ ann + finrank ℂ U = d
  let bU := Module.finBasisOfFinrankEq ℂ U rfl
  let f : (Fin d → ℂ) →ₗ[ℂ] (Fin (finrank ℂ U) → ℂ) :=
    ⟨⟨fun x i => (bU i : Fin d → ℂ) ⬝ᵥ x, fun _ _ => funext fun _ => dotProduct_add _ _ _⟩,
     fun _ _ => funext fun _ => by simp [dotProduct_smul]⟩
  have hker : ker f = ann := by
    ext x; simp only [mem_ker, ann, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hx y hy
      have hyEq : y = ∑ i, (bU.repr ⟨y, hy⟩ i) • (bU i : Fin d → ℂ) := by
        have h := congrArg Subtype.val (bU.sum_repr ⟨y, hy⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      rw [hyEq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hxi : (bU i : Fin d → ℂ) ⬝ᵥ x = 0 := congrFun hx i
      rw [smul_dotProduct, hxi, smul_zero]
    · intro hx; exact funext fun i => hx (bU i).val (bU i).property
  have hRange : range f = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψne, hψker⟩ := (range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let c : Fin (finrank ℂ U) → ℂ := fun i => ψ (Pi.single i 1)
    have hψe (w : Fin (finrank ℂ U) → ℂ) : ψ w = ∑ i, c i * w i := by
      conv_lhs => rw [show w = ∑ i, w i • Pi.single i (1 : ℂ) from
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hlin : ∑ i, c i • (bU i : Fin d → ℂ) = 0 := funext fun j => by
      have hj := mem_ker.mp (hψker ⟨Pi.single j 1, rfl⟩)
      rw [hψe] at hj
      simpa [f, Finset.sum_apply, dotProduct_single] using hj
    have hc0 := Fintype.linearIndependent_iff.mp
      (bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)) c hlin
    exact hψne <| LinearMap.ext fun w => by rw [hψe]; simp [hc0]
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [hRange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hr
  omega

/-- Every irreducible matrix subspace of dimension `d ≤ 3` satisfies `HasWordExpansion`. -/
theorem hasWordExpansion_of_irreducible_le_three {d : ℕ} (hd : d ≤ 3)
    (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    HasWordExpansion S₀ := by
  by_cases hBot : S₀ = ⊥
  · intro p hp K hKS
    have hKbot : K = ⊥ := le_bot_iff.mp (hBot ▸ hKS)
    rw [hKbot, finrank_bot]; exact Nat.zero_le _
  rcases (by omega : d = 0 ∨ (1 ≤ d ∧ d ≤ 2) ∨ d = 3) with rfl | ⟨hd1, hd2⟩ | rfl
  · intro p hp K _; simp [Module.finrank_zero_of_subsingleton]
  · obtain ⟨G, hG, hGu⟩ := exists_isUnit_mem_of_irreducible_le_two hd1 hd2 S₀ hBot hIrr
    exact hasWordExpansion_of_unit_mem hG hGu
  · obtain ⟨_, G, hGsq, hGu⟩ :=
      exists_isUnit_mem_sq_and_finrank_le_sq_of_irreducible_fin_three S₀ hIrr
    refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
      (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · rw [wordExpand_one]
    · rw [wordExpand_two]
      exact finrank_le_finrank_mul_add_mul_of_irreducible_le_three (by omega) S₀ hIrr hKS

/-- Every irreducible `(d - 1, 1)`-compressed subspace (`d ≥ 3`) satisfies `HasWordExpansion`. -/
theorem hasWordExpansion_of_compressed_pred_one {d : ℕ} (hd : 3 ≤ d)
    (S₀ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hIrr : ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ M ∈ S₀, ∀ v ∈ W, M *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (V W : Submodule ℂ (Fin d → ℂ)) (hV : finrank ℂ V = d - 1) (hW : finrank ℂ W = 1)
    (hComp : ∀ M ∈ S₀, ∀ v ∈ V, M *ᵥ v ∈ W) :
    HasWordExpansion S₀ := by
  obtain ⟨G, hGsq, hGu⟩ :=
    exists_isUnit_mem_sq_of_compressed_pred_one hd S₀ hIrr V W hV hW hComp
  refine hasWordExpansion_of_unit_mem_pow (q := 2) (by norm_num)
    (by rwa [pow_two]) hGu fun m hm hle K hKS => ?_
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · rw [wordExpand_one]
  · rw [wordExpand_two]
    exact finrank_le_finrank_mul_add_mul_of_compressed_pred_one hd S₀ hIrr V W hV hW hComp hKS

end Matrix

namespace Kraus

/-- The length-`n` word span of a Kraus family `K` equals the `n`-th submodule power of its
one-step Kraus span `Kraus.wordSpan K 1`. Source context: arXiv:1708.00029, Theorem 4.1;
`docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`. -/
theorem wordSpan_eq_pow_one {ι : Type*} {D : ℕ}
    (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    ∀ n : ℕ, Kraus.wordSpan K n = (Kraus.wordSpan K 1) ^ n
  | 0 => by rw [pow_zero, Kraus.wordSpan_zero, Submodule.one_eq_span]
  | n + 1 => by rw [Kraus.wordSpan_succ, pow_succ, wordSpan_eq_pow_one K n]

end Kraus
