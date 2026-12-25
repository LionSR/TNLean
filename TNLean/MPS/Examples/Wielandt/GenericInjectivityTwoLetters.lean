/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.GenericInjectivityLength

/-!
# A generic tensor with two letters is injective on `O(log D)` sites

For every `d ≥ 2` and every `D ≥ 1` a generic matrix product tensor is injective after blocking
`5 ⌊log₂ D⌋ + 2` sites. For `d ≥ 4` the length `2 ⌈log₂ D⌉` of
`MPSTensor.exists_mvPolynomial_isNBlkInjective_clog` is shorter. By
`MPSTensor.exists_mvPolynomial_isNBlkInjective` one tensor with two letters is enough. Let
`K = 2 ^ k ≤ D < 2 K` and `r = D - K`. The two letters are partial injections of the labels
`0, …, D - 1`:

* the letter `0` maps `x` to `2 x` if `2 x < K`, and is undefined otherwise;
* on the labels below `K` let `g x = 2 x + 1` if `2 x < K` and `g x = 2 x - K` otherwise. The letter
  `1` maps `x` to `g x`, but for `x < r` it makes a stop at the label `K + x` on the way.

The word `0 ⋯ 0` of length `k` is the matrix unit `|0⟩⟨0|`. The binary digits of a label give a word
that reaches it from `0`, and doubling modulo `K` leads from every label to `0`, both in `2 k + 1`
steps.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 1697–1699.
-/

public section

namespace MPSTensor

variable {D : ℕ}

section Paths

variable (T : Fin 2 → ℕ → ℕ → Prop)

/-- The matrices of two relations between labels. -/
private noncomputable def relTensor (D : ℕ) (i : Fin 2) : Matrix (Fin D) (Fin D) ℂ := by
  classical exact Matrix.of fun a c ↦ if T i a c then 1 else 0

/-- The relation of a word: a path whose steps are given by the letters. -/
private def Path (D : ℕ) : List (Fin 2) → ℕ → ℕ → Prop
  | [], a, c => a = c
  | i :: w, a, c => ∃ b < D, T i a b ∧ Path D w b c

variable {T}

private theorem path_append {u v : List (Fin 2)} {a b c : ℕ} (h : Path T D u a b)
    (h' : Path T D v b c) : Path T D (u ++ v) a c := by
  induction u generalizing a with
  | nil => exact h ▸ h'
  | cons i u ih => obtain ⟨x, hx, h1, h2⟩ := h; exact ⟨x, hx, h1, ih h2⟩

private theorem exists_of_path_append {u v : List (Fin 2)} {a c : ℕ} (ha : a < D)
    (h : Path T D (u ++ v) a c) : ∃ b < D, Path T D u a b ∧ Path T D v b c := by
  induction u generalizing a with
  | nil => exact ⟨a, ha, rfl, h⟩
  | cons i u ih =>
    obtain ⟨x, hx, h1, h2⟩ := h
    obtain ⟨b, hb, h3, h4⟩ := ih hx h2
    exact ⟨b, hb, ⟨x, hx, h1, h3⟩, h4⟩

private theorem path_functional (hT : ∀ i a b c, T i a b → T i a c → b = c) {w : List (Fin 2)}
    {a b c : ℕ} (h : Path T D w a b) (h' : Path T D w a c) : b = c := by
  induction w generalizing a with
  | nil => exact h.symm.trans h'
  | cons i w ih =>
    obtain ⟨x, -, h1, h2⟩ := h
    obtain ⟨y, -, h3, h4⟩ := h'
    exact ih h2 (hT i _ _ _ h1 h3 ▸ h4)

private theorem path_injective (hT : ∀ i a b c, a < D → b < D → T i a c → T i b c → a = b)
    {w : List (Fin 2)} {a b c : ℕ} (ha : a < D) (hb : b < D) (h : Path T D w a c)
    (h' : Path T D w b c) : a = b := by
  induction w generalizing a b with
  | nil => exact h.trans h'.symm
  | cons i w ih =>
    obtain ⟨x, hx, h1, h2⟩ := h
    obtain ⟨y, hy, h3, h4⟩ := h'
    exact hT i _ _ _ ha hb h1 (ih hx hy h2 h4 ▸ h3)

open Classical in
private theorem evalWord_relTensor (hT : ∀ i a b c, T i a b → T i a c → b = c)
    (w : List (Fin 2)) (a c : Fin D) :
    Kraus.evalWord (relTensor T D) w a c = if Path T D w a c then 1 else 0 := by
  induction w generalizing a with
  | nil =>
    simp only [Kraus.evalWord_nil, Path, Matrix.one_apply, Fin.ext_iff]
    congr
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, Matrix.mul_apply, relTensor, Matrix.of_apply, ih, ite_mul,
      one_mul, zero_mul, ← ite_and]
    by_cases h : Path T D (i :: w) a c
    · obtain ⟨b, hb, h1, h2⟩ := h
      rw [ite_eq_left ⟨b, hb, h1, h2⟩, Finset.sum_eq_single ⟨b, hb⟩ (fun x _ hx ↦
        ite_eq_right fun h' ↦ hx (Fin.ext (hT i _ _ _ h'.1 h1))) (by simp)]
      exact ite_eq_left ⟨h1, h2⟩
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h' ↦ h ⟨x, x.isLt, h'⟩

/-- If a word is the matrix unit at the label `0`, and `0` can be reached from every label and
reaches every label in `m` steps, then the words of length `m + n + m` span all matrices. -/
private theorem isNBlkInjective_relTensor {m n : ℕ}
    (hfun : ∀ i a b c, T i a b → T i a c → b = c)
    (hinj : ∀ i a b c, a < D → b < D → T i a c → T i b c → a = b) (z : List (Fin 2))
    (hz : z.length = n) (hz0 : Path T D z 0 0) (hz1 : ∀ a b, Path T D z a b → a = 0 ∧ b = 0)
    (hto : ∀ a < D, ∃ w, w.length = m ∧ Path T D w a 0)
    (hfrom : ∀ c < D, ∃ w, w.length = m ∧ Path T D w 0 c) :
    Kraus.IsNBlkInjective (relTensor T D) (m + n + m) := by
  classical
  refine eq_top_iff.mpr fun X _ ↦ ?_
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_
  obtain ⟨u, hu, hua⟩ := hto a a.isLt
  obtain ⟨v, hv, hvc⟩ := hfrom c c.isLt
  have hmem := Kraus.evalWord_mem_wordSpan (relTensor T D) (u ++ z ++ v)
  have h : Kraus.evalWord (relTensor T D) (u ++ z ++ v) = Matrix.single a c 1 := by
    ext x y
    rw [evalWord_relTensor hfun, Matrix.single_apply]
    refine ite_congr (propext ⟨fun h ↦ ?_, ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl
    · obtain ⟨b, hb, h1, h2⟩ := exists_of_path_append x.isLt h
      obtain ⟨b', hb', h3, h4⟩ := exists_of_path_append x.isLt h1
      obtain ⟨rfl, rfl⟩ := hz1 _ _ h4
      exact ⟨Fin.ext (path_injective hinj a.isLt x.isLt hua h3),
        Fin.ext (path_functional hfun hvc h2)⟩
    · rintro ⟨rfl, rfl⟩
      exact path_append (path_append hua hz0) hvc
  rw [h, List.length_append, List.length_append, hu, hz, hv] at hmem
  simpa using Submodule.smul_mem _ (X a c) hmem

end Paths

/-- The two partial injections, for `D = K + r`. -/
private def doublingStep (K r : ℕ) (i : Fin 2) (x y : ℕ) : Prop :=
  if i = 0 then y = 2 * x ∧ y < K else
    (x < r ∧ y = K + x) ∨
      (r ≤ x ∧ x < K ∧ (2 * x < K ∧ y = 2 * x + 1 ∨ K ≤ 2 * x ∧ y + K = 2 * x)) ∨
      (K ≤ x ∧ (2 * (x - K) < K ∧ y = 2 * (x - K) + 1 ∨ K ≤ 2 * (x - K) ∧ y + K = 2 * (x - K)))

variable {K r : ℕ}

private theorem path_replicate_zero (hK : 0 < K) (n : ℕ) :
    Path (doublingStep K r) (K + r) (List.replicate n 0) 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨0, by omega, by simp [doublingStep, hK], ih⟩

private theorem eq_two_pow_mul_of_path {n a b : ℕ}
    (h : Path (doublingStep K r) (K + r) (List.replicate n 0) a b) :
    b = 2 ^ n * a ∧ (n ≠ 0 → b < K) := by
  induction n generalizing a with
  | zero => exact ⟨by simpa [Path] using h.symm, by simp⟩
  | succ n ih =>
    obtain ⟨x, -, hx, h⟩ := h
    simp only [doublingStep, ↓reduceIte] at hx
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨by rw [h1, hx.1]; ring, fun _ ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [h1] using hx.2
    · exact h2 hn

/-- One application of `g`, in one or two steps. -/
private theorem exists_path_g (_ : r < K) {x y : ℕ} (hx : x < K) (hy : y < K)
    (hg : 2 * x < K ∧ y = 2 * x + 1 ∨ K ≤ 2 * x ∧ y + K = 2 * x) :
    ∃ w, w.length ≤ 2 ∧ Path (doublingStep K r) (K + r) w x y := by
  by_cases h : x < r
  · refine ⟨[1, 1], le_rfl, K + x, by omega, ?_, y, by omega, ?_, rfl⟩ <;>
      simp only [doublingStep] <;> grind
  · refine ⟨[1], by simp, y, by omega, ?_, rfl⟩
    simp only [doublingStep]
    grind

/-- Every label below `2 ^ j ≤ K` is reached from `0` in at most `2 j` steps. -/
private theorem exists_path_from_zero {k : ℕ} (hr : r < 2 ^ k) (j : ℕ) (hj : j ≤ k) :
    ∀ y < 2 ^ j, ∃ w, w.length ≤ 2 * j ∧ Path (doublingStep (2 ^ k) r) (2 ^ k + r) w 0 y := by
  induction j with
  | zero => exact fun y hy ↦ ⟨[], le_rfl, by simp at hy; exact hy.symm⟩
  | succ j ih =>
    intro y hy
    have hjk : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hj
    rw [pow_succ] at hy hjk
    obtain ⟨w, hw, h⟩ := ih (by omega) (y / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · exact ⟨w ++ [0], by simp; omega, path_append h
        ⟨y, by omega, by simp only [doublingStep, ↓reduceIte]; omega, rfl⟩⟩
    · obtain ⟨u, hu, h'⟩ := exists_path_g hr (x := y / 2) (y := y) (by omega) (by omega) (by omega)
      exact ⟨w ++ u, by simp; omega, path_append h h'⟩

/-- From a label `x < K` with `2 ^ j x` divisible by `K` the label `0` is reached in at most `2 j`
steps. -/
private theorem exists_path_to_zero (hr : r < K) (hK : 2 ∣ K) (j : ℕ) :
    ∀ x < K, K ∣ 2 ^ j * x → ∃ w, w.length ≤ 2 * j ∧ Path (doublingStep K r) (K + r) w x 0 := by
  induction j with
  | zero =>
    intro x hx h
    exact ⟨[], le_rfl, Nat.eq_zero_of_dvd_of_lt (by simpa using h) hx⟩
  | succ j ih =>
    intro x hx h
    by_cases h2 : 2 * x < K
    · obtain ⟨w, hw, hp⟩ := ih (2 * x) h2 (by rwa [← mul_assoc, ← pow_succ])
      exact ⟨0 :: w, by simp; omega, 2 * x, by omega, by simp [doublingStep, h2], hp⟩
    · obtain ⟨w, hw, hp⟩ := ih (2 * x - K) (by omega) (by
        rw [Nat.mul_sub, ← mul_assoc, ← pow_succ]
        exact Nat.dvd_sub h (dvd_mul_left _ _))
      obtain ⟨u, hu, h'⟩ := exists_path_g hr (x := x) (y := 2 * x - K) hx (by omega) (by omega)
      exact ⟨u ++ w, by simp; omega, path_append h' hp⟩

/-- For `2 ^ k ≤ D < 2 ^ (k + 1)` with `k ≥ 1` the words of length `5 k + 2` span all matrices. -/
private theorem doublingTensor_isNBlkInjective {k : ℕ} (hk : k ≠ 0) (hr : r < 2 ^ k) :
    Kraus.IsNBlkInjective (relTensor (doublingStep (2 ^ k) r) (2 ^ k + r)) (5 * k + 2) := by
  have hK : 2 ∣ 2 ^ k := dvd_pow_self 2 hk
  have hpos : 0 < 2 ^ k := by positivity
  rw [show 5 * k + 2 = (2 * k + 1) + k + (2 * k + 1) by ring]
  refine isNBlkInjective_relTensor ?_ ?_ (List.replicate k 0) (by simp)
    (path_replicate_zero hpos k) (fun a b h ↦ ?_) (fun a ha ↦ ?_) fun c hc ↦ ?_
  · generalize 2 ^ k = K at *
    intro i a b c h h'
    simp only [doublingStep] at h h'
    split_ifs at h h' <;> omega
  · generalize 2 ^ k = K at *
    intro i a b c ha hb h h'
    simp only [doublingStep] at h h'
    split_ifs at h h' <;> omega
  · obtain ⟨h1, h2⟩ := eq_two_pow_mul_of_path h
    have ha : a = 0 := by
      by_contra ha
      have := Nat.le_mul_of_pos_right (2 ^ k) (Nat.pos_of_ne_zero ha)
      have := h2 hk
      omega
    exact ⟨ha, by rw [h1, ha, mul_zero]⟩
  · obtain ⟨w, hw, h⟩ : ∃ w, w.length ≤ 2 * k + 1 ∧
        Path (doublingStep (2 ^ k) r) (2 ^ k + r) w a 0 := by
      by_cases hlt : a < 2 ^ k
      · obtain ⟨w, hw, h⟩ := exists_path_to_zero hr hK k a hlt (dvd_mul_right _ _)
        exact ⟨w, by omega, h⟩
      · obtain ⟨y, hy, hg⟩ : ∃ y < 2 ^ k, 2 * (a - 2 ^ k) < 2 ^ k ∧ y = 2 * (a - 2 ^ k) + 1 ∨
            2 ^ k ≤ 2 * (a - 2 ^ k) ∧ y + 2 ^ k = 2 * (a - 2 ^ k) := by
          by_cases h2 : 2 * (a - 2 ^ k) < 2 ^ k
          · exact ⟨2 * (a - 2 ^ k) + 1, by omega, .inl ⟨h2, rfl⟩⟩
          · exact ⟨2 * (a - 2 ^ k) - 2 ^ k, by omega, .inr ⟨by omega, by omega⟩⟩
        obtain ⟨w, hw, h⟩ := exists_path_to_zero hr hK k y hy (dvd_mul_right _ _)
        refine ⟨1 :: w, by simp; omega, y, by omega, ?_, h⟩
        simp only [doublingStep]
        grind
    exact ⟨w ++ List.replicate (2 * k + 1 - w.length) 0, by simp; omega,
      path_append h (path_replicate_zero hpos _)⟩
  · obtain ⟨w, hw, h⟩ : ∃ w, w.length ≤ 2 * k + 1 ∧
        Path (doublingStep (2 ^ k) r) (2 ^ k + r) w 0 c := by
      by_cases hlt : c < 2 ^ k
      · obtain ⟨w, hw, h⟩ := exists_path_from_zero hr k le_rfl c hlt
        exact ⟨w, by omega, h⟩
      · obtain ⟨w, hw, h⟩ := exists_path_from_zero hr k le_rfl (c - 2 ^ k) (by omega)
        refine ⟨w ++ [1], by simp; omega, path_append h ⟨c, hc, ?_, rfl⟩⟩
        simp only [doublingStep]
        grind
    exact ⟨List.replicate (2 * k + 1 - w.length) 0 ++ w, by simp; omega,
      path_append (path_replicate_zero hpos _) h⟩

/-- **A generic tensor is injective on `O(log D)` sites.** For `d ≥ 2` and `D ≥ 1` there is a
nonzero polynomial in the entries of `d` matrices of size `D` such that every tensor at which it
does not vanish is injective after blocking `5 ⌊log₂ D⌋ + 2` sites.
Source: arXiv:1010.3732, lines 1697–1699. -/
theorem exists_mvPolynomial_isNBlkInjective_log {d : ℕ} (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 →
        Kraus.IsNBlkInjective A (5 * Nat.log 2 D + 2) := by
  obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin D) (Fin D) ℂ,
      Kraus.IsNBlkInjective B (5 * Nat.log 2 D + 2) := by
    rcases Nat.lt_or_ge 1 D with h | h
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_log_le_self 2 hD.ne')
      have hlt := Nat.lt_pow_succ_log_self one_lt_two D
      rw [pow_succ] at hlt
      have hk : Nat.log 2 D ≠ 0 := (Nat.log_pos one_lt_two h).ne'
      generalize Nat.log 2 D = k at *
      subst hr
      exact ⟨_, doublingTensor_isNBlkInjective hk (by omega)⟩
    · obtain rfl : D = 1 := by omega
      refine ⟨fun _ ↦ 1, eq_top_iff.mpr fun X _ ↦ ?_⟩
      have h1 : X = X 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ 0, ?_⟩)
      simp [Kraus.evalWord]
  obtain ⟨A, hA⟩ := exists_isNBlkInjective_of_embedding hB (Fin.castLEEmb hd)
  exact exists_mvPolynomial_isNBlkInjective hA

end MPSTensor
