/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
import QICLean.Algebra.Matrix.MatrixAux
public import TNLean.MPS.Preparation.Tree.IsometryTree

/-!
# The entropy of an interval in a tree tensor network

Consider a binary tree of isometries of depth `h` with one site at each leaf, so with `2^h` sites,
and virtual dimension `χ`. A set of sites that is the union of the leaves of `c` disjoint subtrees
is cut off by `c` links, and its reduced density matrix has rank at most `χ^c`. An interval of `L`
sites is the union of at most `2 log₂ L + 2` such sets. So its entropy is at most
`(2 log₂ L + 2) log χ`, whatever the number of sites.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 523 (Section II.F) and line 1003 (Section III)]
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace MPSPreparation.IsometryTree

variable {d χ h n : ℕ}

open Classical in
/-- The number of links that cut off the set `S` of leaves: the number of maximal subtrees with all
leaves in `S`. -/
noncomputable def cutLinks : {h n : ℕ} → IsometryTree d χ 1 h n → (Fin n → Prop) → ℕ
  | _, _, .leaf _ _ _ _, S => if ∀ i, ¬S i then 0 else 1
  | _, _, .fork (n₁ := n₁) (n₂ := n₂) l r _ _, S =>
    if ∀ i, ¬S i then 0 else if ∀ i, S i then 1 else
      cutLinks l (fun i ↦ S (Fin.castAdd n₂ i)) + cutLinks r fun i ↦ S (Fin.natAdd n₁ i)

private lemma cutLinks_of_forall_not (T : IsometryTree d χ 1 h n) {S : Fin n → Prop}
    (hS : ∀ i, ¬S i) : T.cutLinks S = 0 := by
  cases T <;> simp [cutLinks, hS]

private lemma cutLinks_of_forall (T : IsometryTree d χ 1 h n) {S : Fin n → Prop}
    (hS : ∀ i, S i) : T.cutLinks S ≤ 1 := by
  cases T <;> simp only [cutLinks, hS] <;> split_ifs <;> simp_all

private lemma cutLinks_fork_le {n₁ n₂ : ℕ} (l : IsometryTree d χ 1 h n₁)
    (r : IsometryTree d χ 1 h n₂) (W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ) (hW : W.IsIsometry)
    {S : Fin (n₁ + n₂) → Prop} (hS : ¬∀ i, S i) :
    (fork l r W hW).cutLinks S ≤
      l.cutLinks (fun i ↦ S (Fin.castAdd n₂ i)) + r.cutLinks fun i ↦ S (Fin.natAdd n₁ i) := by
  rw [cutLinks]
  split_ifs <;> simp

private lemma size_eq (T : IsometryTree d χ 1 h n) : n = 2 ^ h := by
  induction T with
  | leaf V hV hn hR => simpa using le_antisymm hR hn
  | fork l r W hW ih₁ ih₂ => rw [ih₁, ih₂, pow_succ, mul_two]

/-- A cut through `c` links factors the amplitudes through a space of dimension `χ^c`. -/
private lemma exists_factor (T : IsometryTree d χ 1 h n) (S : Fin n → Prop) [DecidablePred S] :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → (Fin n → Fin d) → ℂ)
      (G : ι → Fin χ → (Fin n → Fin d) → ℂ), Fintype.card ι ≤ χ ^ T.cutLinks S ∧
      ∀ x y a, T.matrix (fun i ↦ if S i then x i else y i) a = ∑ m, F m x * G m a y := by
  classical
  have hempty {h n : ℕ} (T : IsometryTree d χ 1 h n) (S : Fin n → Prop) [DecidablePred S]
      (hS : ∀ i, ¬S i) : ∃ (ι : Type) (_ : Fintype ι) (F : ι → (Fin n → Fin d) → ℂ)
      (G : ι → Fin χ → (Fin n → Fin d) → ℂ), Fintype.card ι ≤ χ ^ T.cutLinks S ∧
      ∀ x y a, T.matrix (fun i ↦ if S i then x i else y i) a = ∑ m, F m x * G m a y :=
    ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ a y ↦ T.matrix y a,
      by simp [cutLinks_of_forall_not T hS], by simp [hS]⟩
  have hfull {h n : ℕ} (T : IsometryTree d χ 1 h n) (S : Fin n → Prop) [DecidablePred S]
      (hS : ∀ i, S i) (hc : T.cutLinks S = 1) :
      ∃ (ι : Type) (_ : Fintype ι) (F : ι → (Fin n → Fin d) → ℂ)
      (G : ι → Fin χ → (Fin n → Fin d) → ℂ), Fintype.card ι ≤ χ ^ T.cutLinks S ∧
      ∀ x y a, T.matrix (fun i ↦ if S i then x i else y i) a = ∑ m, F m x * G m a y :=
    ⟨Fin χ, inferInstance, fun m x ↦ T.matrix x m, fun m a _ ↦ if m = a then 1 else 0,
      by simp [hc], by simp [hS]⟩
  induction T with
  | leaf V hV hn hR =>
    obtain rfl := le_antisymm hR hn
    by_cases hS : ∀ i, ¬S i
    · exact hempty _ S hS
    · refine hfull _ S (fun i ↦ ?_) (by simp only [cutLinks, hS, ite_false])
      push Not at hS
      obtain ⟨j, hj⟩ := hS
      rwa [Subsingleton.elim i j]
  | @fork h n₁ n₂ l r W hW ih₁ ih₂ =>
    by_cases hS : ∀ i, ¬S i
    · exact hempty _ S hS
    by_cases hS' : ∀ i, S i
    · exact hfull _ S hS' (by rw [cutLinks]; split_ifs; rfl)
    obtain ⟨ι₁, _, F₁, G₁, h₁, e₁⟩ := ih₁ fun i ↦ S (Fin.castAdd n₂ i)
    obtain ⟨ι₂, _, F₂, G₂, h₂, e₂⟩ := ih₂ fun i ↦ S (Fin.natAdd n₁ i)
    refine ⟨ι₁ × ι₂, inferInstance,
      fun m x ↦ F₁ m.1 (fun i ↦ x (Fin.castAdd n₂ i)) * F₂ m.2 fun i ↦ x (Fin.natAdd n₁ i),
      fun m a y ↦ ∑ e : Fin 2 → Fin χ, G₁ m.1 (e 0) (fun i ↦ y (Fin.castAdd n₂ i)) *
        G₂ m.2 (e 1) (fun i ↦ y (Fin.natAdd n₁ i)) * W e a, ?_, fun x y a ↦ ?_⟩
    · simp only [cutLinks, hS, hS', ite_false, Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul h₁ h₂
    · rw [matrix_fork_apply]
      simp only [e₁ (fun i ↦ x (Fin.castAdd n₂ i)) fun i ↦ y (Fin.castAdd n₂ i),
        e₂ (fun i ↦ x (Fin.natAdd n₁ i)) fun i ↦ y (Fin.natAdd n₁ i),
        Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_comm.trans <| (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans <|
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun e _ ↦ by ring

private lemma cutLinks_prefix (T : IsometryTree d χ 1 h n) (l : ℕ) :
    T.cutLinks (fun i ↦ i.val < l) ≤ Nat.log 2 l + 1 := by
  induction T generalizing l with
  | leaf V hV hn hR => simp only [cutLinks]; split_ifs <;> omega
  | @fork h n₁ n₂ L R W hW ih₁ ih₂ =>
    by_cases hS : ∀ i : Fin (n₁ + n₂), i.val < l
    · exact (cutLinks_of_forall _ hS).trans (by omega)
    refine (cutLinks_fork_le L R W hW hS).trans ?_
    rcases le_or_gt l n₁ with hl | hl
    · rw [cutLinks_of_forall_not R fun i ↦ by simp only [Fin.val_natAdd]; omega, add_zero]
      exact ih₁ l
    · have h1 := cutLinks_of_forall L (S := fun i ↦ (Fin.castAdd n₂ i).val < l)
        fun i ↦ by simp only [Fin.val_castAdd]; omega
      have h2 := ih₂ (l - n₁)
      have h3 : (fun i : Fin n₂ ↦ (Fin.natAdd n₁ i).val < l) = fun i ↦ i.val < l - n₁ := by
        funext i; simp only [Fin.val_natAdd, eq_iff_iff]; omega
      have hlt : l < n₁ + n₂ := by
        by_contra! hge
        exact hS fun i ↦ i.isLt.trans_le hge
      have e1 := size_eq L
      have e2 := size_eq R
      have h4 : Nat.log 2 (l - n₁) < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have h5 : h ≤ Nat.log 2 l := Nat.le_log_of_pow_le one_lt_two (by omega)
      rw [h3]
      omega

private lemma cutLinks_suffix (T : IsometryTree d χ 1 h n) (j : ℕ) :
    T.cutLinks (fun i ↦ j ≤ i.val) ≤ Nat.log 2 (n - j) + 1 := by
  induction T generalizing j with
  | leaf V hV hn hR => simp only [cutLinks]; split_ifs <;> omega
  | @fork h n₁ n₂ L R W hW ih₁ ih₂ =>
    by_cases hS : ∀ i : Fin (n₁ + n₂), j ≤ i.val
    · exact (cutLinks_of_forall _ hS).trans (by omega)
    refine (cutLinks_fork_le L R W hW hS).trans ?_
    rcases le_or_gt n₁ j with hj | hj
    · rw [cutLinks_of_forall_not L fun i ↦ by simp only [Fin.val_castAdd]; omega, zero_add]
      have h3 : (fun i : Fin n₂ ↦ j ≤ (Fin.natAdd n₁ i).val) = fun i ↦ j - n₁ ≤ i.val := by
        funext i; simp only [Fin.val_natAdd, eq_iff_iff]; omega
      rw [h3, show n₁ + n₂ - j = n₂ - (j - n₁) by omega]
      exact ih₂ _
    · have h1 := cutLinks_of_forall R (S := fun i ↦ j ≤ (Fin.natAdd n₁ i).val)
        fun i ↦ by simp only [Fin.val_natAdd]; omega
      have h2 := ih₁ j
      have hj0 : 0 < j := by
        by_contra! h0
        exact hS fun i ↦ by omega
      have e1 := size_eq L
      have e2 := size_eq R
      have h4 : Nat.log 2 (n₁ - j) < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have h5 : h ≤ Nat.log 2 (n₁ + n₂ - j) := Nat.le_log_of_pow_le one_lt_two (by omega)
      simp only [Fin.val_castAdd] at h2 ⊢
      omega

/-- An interval of `L` sites is cut off by at most `2 log₂ L + 2` links, whatever the size of the
tree. Source: CPGSV21, line 523. -/
theorem cutLinks_interval_le (T : IsometryTree d χ 1 h n) (i₀ L : ℕ) (hL : i₀ + L ≤ n) :
    T.cutLinks (fun i ↦ i₀ ≤ i.val ∧ i.val < i₀ + L) ≤ 2 * Nat.log 2 L + 2 := by
  induction T generalizing i₀ with
  | leaf V hV hn hR => simp only [cutLinks]; split_ifs <;> omega
  | @fork h n₁ n₂ A B W hW ih₁ ih₂ =>
    by_cases hS : ∀ i : Fin (n₁ + n₂), i₀ ≤ i.val ∧ i.val < i₀ + L
    · exact (cutLinks_of_forall _ hS).trans (by omega)
    refine (cutLinks_fork_le A B W hW hS).trans ?_
    rcases le_or_gt (i₀ + L) n₁ with h1 | h1
    · rw [cutLinks_of_forall_not B fun i ↦ by simp only [Fin.val_natAdd]; omega, add_zero]
      exact ih₁ i₀ h1
    rcases le_or_gt n₁ i₀ with h2 | h2
    · rw [cutLinks_of_forall_not A fun i ↦ by simp only [Fin.val_castAdd]; omega, zero_add]
      have h3 : (fun i : Fin n₂ ↦ i₀ ≤ (Fin.natAdd n₁ i).val ∧ (Fin.natAdd n₁ i).val < i₀ + L) =
          fun i ↦ i₀ - n₁ ≤ i.val ∧ i.val < i₀ - n₁ + L := by
        funext i; simp only [Fin.val_natAdd, eq_iff_iff]; omega
      rw [h3]
      exact ih₂ _ (by omega)
    · have h3 : (fun i : Fin n₁ ↦ i₀ ≤ (Fin.castAdd n₂ i).val ∧
          (Fin.castAdd n₂ i).val < i₀ + L) = fun i ↦ i₀ ≤ i.val := by
        funext i; simp only [Fin.val_castAdd, eq_iff_iff]; omega
      have h4 : (fun i : Fin n₂ ↦ i₀ ≤ (Fin.natAdd n₁ i).val ∧ (Fin.natAdd n₁ i).val < i₀ + L) =
          fun i ↦ i.val < i₀ + L - n₁ := by
        funext i; simp only [Fin.val_natAdd, eq_iff_iff]; omega
      rw [h3, h4]
      have h5 := cutLinks_suffix A i₀
      have h6 := cutLinks_prefix B (i₀ + L - n₁)
      have h7 : Nat.log 2 (n₁ - i₀) ≤ Nat.log 2 L := Nat.log_mono_right (by omega)
      have h8 : Nat.log 2 (i₀ + L - n₁) ≤ Nat.log 2 L := Nat.log_mono_right (by omega)
      omega

/-- The amplitudes of the state with vector `v` at the root, as a matrix from the sites outside `S`
to the sites in `S`. -/
noncomputable def regionMatrix (T : IsometryTree d χ 1 h n) (v : Fin χ → ℂ) (S : Fin n → Prop)
    [DecidablePred S] : Matrix ({i // S i} → Fin d) ({i // ¬S i} → Fin d) ℂ :=
  .of fun x y ↦ (T.matrix *ᵥ v) ((Equiv.piEquivPiSubtypeProd S fun _ ↦ Fin d).symm (x, y))

/-- The reduced density matrix of the sites in `S`. -/
noncomputable def regionDensity (T : IsometryTree d χ 1 h n) (v : Fin χ → ℂ) (S : Fin n → Prop)
    [DecidablePred S] : Matrix ({i // S i} → Fin d) ({i // S i} → Fin d) ℂ :=
  T.regionMatrix v S * (T.regionMatrix v S)ᴴ

theorem regionDensity_posSemidef (T : IsometryTree d χ 1 h n) (v : Fin χ → ℂ) (S : Fin n → Prop)
    [DecidablePred S] : (T.regionDensity v S).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- The reduced density matrix has trace one for a unit vector at the root. -/
theorem trace_regionDensity (T : IsometryTree d χ 1 h n) {v : Fin χ → ℂ} (hv : star v ⬝ᵥ v = 1)
    (S : Fin n → Prop) [DecidablePred S] : (T.regionDensity v S).trace = 1 := by
  have hT : T.matrixᴴ * T.matrix = 1 := T.isIsometry_matrix
  have h1 : star (T.matrix *ᵥ v) ⬝ᵥ (T.matrix *ᵥ v) = 1 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec,
      hv]
  rw [← h1, dotProduct, ← (Equiv.piEquivPiSubtypeProd S fun _ ↦ Fin d).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [regionDensity, regionMatrix, Matrix.trace, Matrix.mul_apply, mul_comm]

/-- The rank of the reduced density matrix of a set of leaves cut off by `c` links is at most `χ^c`.
Source: CPGSV21, lines 523 and 1003. -/
theorem rank_regionDensity_le (T : IsometryTree d χ 1 h n) (v : Fin χ → ℂ) (S : Fin n → Prop)
    [DecidablePred S] : (T.regionDensity v S).rank ≤ χ ^ T.cutLinks S := by
  obtain ⟨ι, _, F, G, hc, hT⟩ := T.exists_factor S
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hn : 0 < n := T.size_eq ▸ by positivity
    rw [regionDensity, Matrix.rank_self_mul_conjTranspose]
    by_cases h0 : S ⟨0, hn⟩
    · have : IsEmpty ({i // S i} → Fin 0) := ⟨fun x ↦ (x ⟨_, h0⟩).elim0⟩
      exact (Matrix.rank_le_card_height _).trans (by simp)
    · have : IsEmpty ({i // ¬S i} → Fin 0) := ⟨fun x ↦ (x ⟨_, h0⟩).elim0⟩
      exact (Matrix.rank_le_card_width _).trans (by simp)
  let z : Fin n → Fin d := fun _ ↦ ⟨0, hd⟩
  have hM : T.regionMatrix v S =
      (Matrix.of fun (x : {i // S i} → Fin d) m ↦ F m fun i ↦ if hi : S i then x ⟨i, hi⟩ else z i) *
        Matrix.of fun m (y : {i // ¬S i} → Fin d) ↦
          ∑ a, G m a (fun i ↦ if hi : S i then z i else y ⟨i, hi⟩) * v a := by
    ext x y
    have hg : (Equiv.piEquivPiSubtypeProd S fun _ ↦ Fin d).symm (x, y) = fun i ↦ if S i then
        (if hi : S i then x ⟨i, hi⟩ else z i) else if hi : S i then z i else y ⟨i, hi⟩ := by
      funext i
      by_cases hi : S i <;> simp [hi]
    rw [regionMatrix, Matrix.of_apply, hg]
    simp only [Matrix.mulVec, dotProduct, hT, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [regionDensity, Matrix.rank_self_mul_conjTranspose, hM]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans hc

/-- **The entropy of an interval grows at most logarithmically with its length.** In a binary tree
of isometries with one site at each leaf, the von Neumann entropy of `L` consecutive sites is at
most `(2 log₂ L + 2) log χ`, whatever the number of sites. Source: CPGSV21, lines 523 and 1003. -/
theorem vonNeumannEntropy_interval_le (T : IsometryTree d χ 1 h n) {v : Fin χ → ℂ}
    (hv : star v ⬝ᵥ v = 1) (i₀ L : ℕ) (hL : i₀ + L ≤ n) :
    vonNeumannEntropy (T.regionDensity v fun i ↦ i₀ ≤ i.val ∧ i.val < i₀ + L)
        (T.regionDensity_posSemidef v _).isHermitian ≤
      (2 * Nat.log 2 L + 2 : ℕ) * Real.log χ := by
  have hχ : 1 ≤ χ := by
    rcases Nat.eq_zero_or_pos χ with rfl | h
    · simp at hv
    · exact h
  refine (vonNeumannEntropy_le_log_rank (T.regionDensity_posSemidef v _)
    (T.trace_regionDensity hv _)).trans ?_
  rw [← Real.log_pow]
  refine Real.log_le_log (by exact_mod_cast
    (T.regionDensity_posSemidef v _).rank_pos_of_trace_one (T.trace_regionDensity hv _)) ?_
  exact_mod_cast (T.rank_regionDensity_le v _).trans
    (Nat.pow_le_pow_right hχ (T.cutLinks_interval_le i₀ L hL))

/-- The compression of a product of one-site operators to the space at the root. -/
noncomputable def productCompression (T : IsometryTree d χ 1 h n)
    (O : Fin n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin χ) (Fin χ) ℂ :=
  T.matrixᴴ * (.of fun σ τ ↦ ∏ i, O i (σ i) (τ i)) * T.matrix

/-- **Contraction from the leaves to the root.** The compression at a vertex is computed from the
two compressions at its descendants, so all matrices kept have size `χ`. Source: CPGSV21,
line 523. -/
theorem productCompression_fork {n₁ n₂ : ℕ} (l : IsometryTree d χ 1 h n₁)
    (r : IsometryTree d χ 1 h n₂) (W : Matrix (Fin 2 → Fin χ) (Fin χ) ℂ) (hW : W.IsIsometry)
    (O : Fin (n₁ + n₂) → Matrix (Fin d) (Fin d) ℂ) :
    (fork l r W hW).productCompression O =
      Wᴴ * (.of fun e e' ↦ l.productCompression (fun i ↦ O (Fin.castAdd n₂ i)) (e 0) (e' 0) *
        r.productCompression (fun i ↦ O (Fin.natAdd n₁ i)) (e 1) (e' 1)) * W := by
  have h1 : (joinMatrix l.matrix r.matrix)ᴴ * (.of fun σ τ ↦ ∏ i, O i (σ i) (τ i)) *
      joinMatrix l.matrix r.matrix =
        .of fun e e' ↦ l.productCompression (fun i ↦ O (Fin.castAdd n₂ i)) (e 0) (e' 0) *
          r.productCompression (fun i ↦ O (Fin.natAdd n₁ i)) (e 1) (e' 1) := by
    have hO : (Matrix.of fun σ τ : Fin (n₁ + n₂) → Fin d ↦ ∏ i, O i (σ i) (τ i)) =
        Matrix.reindex (Fin.appendEquiv n₁ n₂) (Fin.appendEquiv n₁ n₂)
          ((Matrix.of fun σ τ : Fin n₁ → Fin d ↦ ∏ i, O (Fin.castAdd n₂ i) (σ i) (τ i)) ⊗ₖ
            Matrix.of fun σ τ : Fin n₂ → Fin d ↦ ∏ i, O (Fin.natAdd n₁ i) (σ i) (τ i)) := by
      ext σ τ
      rw [Matrix.of_apply, Fin.prod_univ_add]
      rfl
    rw [hO, joinMatrix, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rfl
  rw [productCompression, matrix, Matrix.conjTranspose_mul, ← h1]
  simp only [Matrix.mul_assoc]

end MPSPreparation.IsometryTree
