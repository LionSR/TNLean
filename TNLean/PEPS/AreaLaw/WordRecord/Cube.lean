/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Column
public import TNLean.PEPS.AreaLaw.WordRecord.AreaLaw

/-!
# An area bound from column records in a cube

The regional basis may be entangled. Each occupied basis outcome has a
definite reduced word on each retained column, with the remaining information
encoded by at most `4r R²` letters or blanks. Only the ends of the retained
columns can meet a contact. No restrictions are imposed inside the side strip.
See §5 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace WordRecord

variable {V X Y I J α : Type*} {R r b : ℕ}
  [Fintype V] [DecidableEq V] {Z : V → Type*} [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq α]
  {Ω : EuclideanSpace ℂ (X × Y)} {H : Matrix (X × Y) (X × Y) ℂ} {E Δ K : ℝ}

/-- The microscopic support of a contact bounds its changes of all retained
records. The isometry expresses vectors in the site basis. -/
theorem column_contact (w : X → I → List (α × Bool))
    (e : EuclideanSpace ℂ (X × Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Config Z))
    (site : I → Fin R → V) (read : ∀ i k, Z (site i k) → Option (α × Bool))
    (hread : ∀ x σ, e (component Ω id x) σ ≠ 0 → ∀ i,
      columnWord (fun k ↦ read i k (σ (site i k))) = w x i)
    {A : Matrix (X × Y) (X × Y) ℂ} {B : Matrix (Config Z) (Config Z) ℂ} {D : Finset V}
    (he : ∀ z, e (toEuclideanLin A z) = toEuclideanLin B (e z))
    (hs : B ∈ supportedOperators Z D) (radius : I → ℕ)
    (hface : ∀ i k, site i k ∈ D → k.val < radius i ∨ R ≤ k.val + radius i)
    (i : I) (x y : X) (hd : 4 * radius i < dist (w x i) (w y i)) :
    (⟪component Ω id x, toEuclideanLin A (component Ω id y)⟫_ℂ).re = 0 := by
  rw [← e.inner_map_map, he]
  exact congrArg Complex.re (column_inner_eq_zero hs (site i) (read i)
    (fun k hk hk' h ↦ (hface i k h).elim hk.not_gt hk'.not_ge)
    (fun σ h ↦ hread x σ h i) (fun σ h ↦ hread y σ h i) hd)

variable [Fintype I] [Fintype α] [Fintype J]

/-- A column-record criterion for a strict cubic area law. All constants
on the right except `R` may be fixed independently of the cube. -/
theorem cube_entropy_le (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (w : X → I → List (α × Bool)) (hn : Fintype.card I ≤ R ^ 2)
    (side : X → Fin (4 * r * R ^ 2) → Option (α × Bool))
    (hinj : ∀ x y, 0 < mass Ω x → 0 < mass Ω y → w x = w y → side x = side y → x = y)
    (e : EuclideanSpace ℂ (X × Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Config Z))
    (site : I → Fin R → V) (read : ∀ i k, Z (site i k) → Option (α × Bool))
    (hread : ∀ x σ, e (component Ω id x) σ ≠ 0 → ∀ i,
      columnWord (fun k ↦ read i k (σ (site i k))) = w x i)
    (A : J → Matrix (X × Y) (X × Y) ℂ) (B : J → Matrix (Config Z) (Config Z) ℂ)
    (he : ∀ j z, e (toEuclideanLin (A j) z) = toEuclideanLin (B j) (e z))
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (hK : ∑ j, ‖A j‖ ≤ K * (R : ℝ) ^ 2)
    (D : J → Finset V) (hs : ∀ j, B j ∈ supportedOperators Z (D j))
    (T : J → Finset I) (hb : ∀ j, (T j).card ≤ b)
    (hface : ∀ j i k, site i k ∈ D j → i ∈ T j ∧ (k.val < r ∨ R ≤ k.val + r)) :
    let s := (Fintype.card (α × Bool) : ℝ)
    vonNeumannEntropy (partialTraceRight (vecMulVec Ω.ofLp (star Ω.ofLp)))
      (posSemidef_vecMulVec_self_star _).partialTraceRight.isHermitian ≤
      (4 * r * Real.log (s + 1) + Real.log 2 +
        Real.log (4 * (s + 1)) * (9 *
          (K * (b * ((4 * r : ℝ) * (2 * (s + 1)) ^ (4 * r))) / (2 * Δ)))) * (R : ℝ) ^ 2 := by
  classical
  intro s
  let F := (Fintype.card (α × Bool) + 1) ^ (4 * r * R ^ 2)
  have hf (v) : (univ.filter fun x ↦ 0 < mass Ω x ∧ w x = v).card ≤ F := by
    refine (card_le_card_of_injOn side (t := univ) (fun _ _ ↦ mem_univ _) ?_).trans_eq ?_
    · intro x hx y hy h
      obtain ⟨_, hx', hvx⟩ := mem_filter.mp hx
      obtain ⟨_, hy', hvy⟩ := mem_filter.mp hy
      exact hinj x y hx' hy' (hvx.trans hvy.symm) h
    · simp [F]
  let d (j : J) (i : I) := if i ∈ T j then r else 0
  have hd (j i k) (h : site i k ∈ D j) : k.val < d j i ∨ R ≤ k.val + d j i := by
    obtain ⟨hi, hk⟩ := hface _ _ _ h
    simpa [d, hi] using hk
  refine (entropy_le_of_contacts hH hΩ hg hl hΔ w (by unfold F; positivity : 0 < F)
    hf hbulk (fun i j ↦ 4 * d j i)
    (fun i j ↦ column_contact w e site read hread (he j) (hs j) (d j) (hd j) i)).trans ?_
  let q := (4 * r : ℝ) * (2 * (s + 1)) ^ (4 * r)
  have hq : 0 ≤ q := by unfold q s; positivity
  have hc (j) : (∑ i, ((4 * d j i : ℕ) : ℝ) * (2 * (s + 1)) ^ (4 * d j i)) ≤
      b * q := by
    calc
      _ = ∑ i, if i ∈ T j then q else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ T j <;> simp [hi, d, q]
      _ = ((T j).card : ℝ) * q := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) hq
  have hsum : (∑ j, ‖A j‖ * ∑ i, ((4 * d j i : ℕ) : ℝ) *
      (2 * (s + 1)) ^ (4 * d j i)) ≤ K * (R : ℝ) ^ 2 * (b * q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (show 0 ≤ (b : ℝ) * q by positivity))
    rw [sum_mul]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hn' : (Fintype.card I : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hn
  refine le_trans (b := Real.log F + (R : ℝ) ^ 2 * Real.log 2 +
    Real.log (4 * (s + 1)) * (9 * (K * (R : ℝ) ^ 2 * (b * q) / (2 * Δ)))) ?_ ?_
  · refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn'
      (Real.log_nonneg (by norm_num)))) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsum (by positivity)) (by norm_num))
      (Real.log_nonneg (by linarith))
  · unfold F q s
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)

end WordRecord
