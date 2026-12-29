/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Return
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Continuing a restricted row space around a period

A space of word functions closed under reading a letter gives site-independent
matrices with an initial vector and a final functional. Only one total length
is prescribed. At the end of each period lift the new residual through the
surjection from the initial space. Each such lift removes a fixed prefix.
The final functional puts these prefixes back, using cyclicity.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

/-- A space of functions closed under reading one more letter. -/
def Stable (U : Submodule ℂ (Series d)) : Prop :=
  ∀ (a : Fin d) (g : Series d), g ∈ U → readWord [a] g ∈ U

/-- An extension off a prescribed length with a finite-dimensional realization. -/
def Extends (f : Series d) (n D : ℕ) : Prop :=
  ∃ U : Submodule ℂ (Series d), FiniteDimensional ℂ U ∧ finrank ℂ U ≤ D ∧ Stable U ∧
    ∃ g ∈ U, ∀ w : List (Fin d), w.length = n → g w = f w

/-- A bound on the dimension of a finite sum of spaces. -/
theorem finrank_sum_le {ι : Type} [Fintype ι] (U : ι → Submodule ℂ (Series d))
    [∀ i, FiniteDimensional ℂ (U i)] (h : ∀ i, finrank ℂ (U i) ≤ K) :
    finrank ℂ (⨆ i, U i : Submodule ℂ (Series d)) ≤ Fintype.card ι * K := by
  classical
  let T := LinearMap.lsum ℂ (fun i ↦ ↥(U i)) ℂ (fun i ↦ (U i).subtype)
  have hle : ⨆ i, U i ≤ LinearMap.range T := by
    refine iSup_le fun i g hg ↦ ⟨Pi.single i (⟨g, hg⟩ : U i), ?_⟩
    unfold T
    rw [LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  refine (finrank_mono hle).trans ((LinearMap.finrank_range_le T).trans ?_)
  rw [finrank_pi_fintype]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

theorem stable_sum {ι : Type} {U : ι → Submodule ℂ (Series d)}
    (h : ∀ (i : ι) (a : Fin d) (g : Series d), g ∈ U i → readWord [a] g ∈ ⨆ j, U j) :
    Stable (⨆ i, U i) := by
  intro a g hg
  exact (show ⨆ i, U i ≤ (⨆ i, U i : Submodule ℂ (Series d)).comap (readWord [a])
    from iSup_le fun i x hx ↦ h i a x hx) hg

variable {p : ℕ}

private def evaluate (U : Fin p → Submodule ℂ (Series d)) (s : Fin p → Fin p)
    (A : ∀ j, Fin d → U j →ₗ[ℂ] U (s j)) (out : ∀ j, U j →ₗ[ℂ] ℂ) :
    List (Fin d) → ∀ j, U j →ₗ[ℂ] ℂ
  | [], j => out j
  | a :: w, j => evaluate U s A out w (s j) ∘ₗ A j a

private lemma read_pow (u v : List (Fin d)) (g : Series d) (q : ℕ) :
    readWord v ((addEnd u ^ q) g) = (addEnd u ^ q) (readWord v g) := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', mul_apply_eq_comp, readWord_addEnd, ih, mul_apply_eq_comp]

private lemma continuation (hp : 0 < p)
    (U : Fin p → Submodule ℂ (Series d)) [∀ j, FiniteDimensional ℂ (U j)]
    (s : Fin p → Fin p) (r : Fin p → ℕ)
    (hr : ∀ j, j.val + 1 = (s j).val + r j * p)
    (A : ∀ j, Fin d → U j →ₗ[ℂ] U (s j)) (u : List (Fin d))
    (hA : ∀ j a (g : U j), readWord [a] g.val = (addEnd u ^ r j) (A j a g).val)
    (hd : ∀ j, finrank ℂ (U j) ≤ K) (g : U ⟨0, hp⟩) (x : List (Fin d)) (n : ℕ) :
    Extends (fun w ↦ g.val (w ++ x)) n (p * K) := by
  let out (j : Fin p) : U j →ₗ[ℂ] ℂ :=
    LinearMap.proj x ∘ₗ (addEnd u ^ ((n - j.val) / p)) ∘ₗ (U j).subtype
  let E := evaluate U s A out
  let T (j) : U j →ₗ[ℂ] Series d := LinearMap.pi fun w ↦ E w j
  let V (j) := LinearMap.range (T j)
  refine ⟨⨆ j, V j, inferInstance, ?_, stable_sum ?_,
    T _ g, (le_iSup V ⟨0, hp⟩) (LinearMap.mem_range_self _ _), ?_⟩
  · simpa only [Fintype.card_fin] using finrank_sum_le V
      (fun j ↦ (LinearMap.finrank_range_le (T j)).trans (hd j))
  · rintro j a _ ⟨y, rfl⟩
    exact (le_iSup V (s j)) ⟨A j a y, by ext w; rfl⟩
  · have he (w : List (Fin d)) (j : Fin p) (y : U j) (q : ℕ)
        (hw : q * p + j.val + w.length = n) :
        E w j y = ((addEnd u ^ q) y.val) (w ++ x) := by
      induction w generalizing j q with
      | nil =>
        have hq : (n - j.val) / p = q := by
          rw [show n - j.val = q * p by simp at hw; omega, Nat.mul_div_cancel q hp]
        change ((addEnd u ^ ((n - j.val) / p)) y.val) x = _
        rw [hq, List.nil_append]
      | cons a w ih =>
        have hn : (q + r j) * p + (s j).val + w.length = n := by
          rw [add_mul]; rw [List.length_cons] at hw
          have := hr j
          omega
        change E w (s j) (A j a y) =
          readWord [a] ((addEnd u ^ q) y.val) (w ++ x)
        rw [ih _ _ _ hn, read_pow, hA, pow_add, mul_apply_eq_comp]
    intro w hw
    change E w ⟨0, hp⟩ g = _
    simpa using he w ⟨0, hp⟩ g 0 (by simp [hw])


/-- One chosen row has a continuation of dimension at most \(K^2\).
The initial segment before the repeated windows is evaluated at the end. -/
theorem extends_chosen {f : Series d} {w : List (Fin d)}
    (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : ∀ i ≤ K ^ 2 + 2 * K, finrank ℂ (rows f i) ≤ K)
    (hw : w ∈ chosen f (K ^ 2 + K)) (n : ℕ) :
    Extends (row f w) n (K ^ 2) := by
  obtain ⟨x, v, p, rfl, hp, hpK, hv, he⟩ := repeated_window hc (hr _ (by omega)) hw
  have hx := hw.1
  rw [List.length_append] at hx
  obtain ⟨z, hz, hret⟩ := exists_return hc (hr (v.length + p) (by omega)) hpK hv he
  let U (j : Fin p) := starts f z (v.length + j.val)
  let s (j : Fin p) : Fin p := if h : j.val + 1 < p then ⟨j.val + 1, h⟩ else ⟨0, hp⟩
  let r (j : Fin p) : ℕ := if j.val + 1 < p then 0 else 1
  have hstep (j : Fin p) : j.val + 1 = (s j).val + r j * p := by
    by_cases hj : j.val + 1 < p <;> simp [s, r, hj]
    omega
  let u := v.take p
  have hl (j : Fin p) (a : Fin d) : ∃ A : U j →ₗ[ℂ] U (s j),
      ∀ g : U j, readWord [a] g.val = (addEnd u ^ r j) (A g).val := by
    let G := readWord [a] ∘ₗ (U j).subtype
    let H := (addEnd u ^ r j) ∘ₗ (U (s j)).subtype
    have hsub : LinearMap.range G ≤ LinearMap.range H := by
      rintro _ ⟨g, rfl⟩
      have hg := read_mem_starts f z (v.length + j.val) a g.property
      change readWord [a] g.val ∈ LinearMap.range ((addEnd u ^ r j) ∘ₗ (U (s j)).subtype)
      rw [LinearMap.range_comp, range_subtype]
      by_cases hj : j.val + 1 < p
      · simpa only [U, s, r, hj, ↓reduceDIte, ↓reduceIte, pow_zero, End.one_eq_id, map_id,
          Nat.add_assoc] using hg
      · have hjp : j.val + 1 = p := by omega
        rw [Nat.add_assoc, hjp] at hg
        simpa only [U, s, r, hj, ↓reduceDIte, ↓reduceIte, pow_one, Nat.add_zero] using hret hg
    obtain ⟨A, hA⟩ := lift_linear G H hsub
    exact ⟨A, fun g ↦ (hA g).symm⟩
  choose A hA using hl
  have hd (j : Fin p) : finrank ℂ (U j) ≤ K :=
    (finrank_mono (starts_le _ _ _)).trans (hr _ (by omega))
  have hmem : row f v ∈ U ⟨0, hp⟩ := subset_span ⟨v, ⟨rfl, hz⟩, rfl⟩
  have hm := continuation hp U s r hstep A u hA hd ⟨row f v, hmem⟩ x n
  have heq : row f (x ++ v) = fun t ↦ row f v (t ++ x) := (addEnd_row hc x v).symm
  rw [heq]
  obtain ⟨V, hV, hdV, hsV, hg⟩ := hm
  exact ⟨V, hV, hdV.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hpK), hsV, hg⟩

end MPSTensor.UniformBoundary
