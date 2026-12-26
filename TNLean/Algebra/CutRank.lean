/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
public import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Algebra.Module.FinSpanOfFinrank

/-!
# Rules for the cut rank of a state

The cut rank `ManyBody.cutRank D ψ` of a vector `ψ` on the sites `V` is at most `r` if and only if
the amplitudes factor through `r` elements across the cut between `D` and the other sites. It bounds
the entropy of the reduced density matrix of `D` by its logarithm. It is multiplied by at most the
local dimension if one site changes sides, and it does not grow under a layer of maps that act on
blocks of sites, each inside or outside the region.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V W V' q p : Type*} {D D' : Finset V} {ψ : (V → q) → ℂ}

section

variable [DecidableEq V]

/-- **The cut rank by factorizations.** The cut rank is at most `r` if and only if the amplitudes
factor through `r` elements across the cut. -/
theorem cutRank_le_iff_exists_factor [Finite V] [Finite q] {r : ℕ} :
    cutRank (X := fun _ ↦ q) D ψ ≤ r ↔ ∃ F G : Fin r → (V → q) → ℂ,
      ∀ x y, ψ (fun v ↦ if v ∈ D then x v else y v) = ∑ m, F m x * G m y := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite q
  let e := cutEquiv (fun _ : V ↦ q) D
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := Submodule.exists_fin_span_of_finrank_le
      (cutMatrix (X := fun _ ↦ q) D ψ).mulVecLin.range
      ((Matrix.finrank_range_mulVecLin _).trans_le h)
    have hcol (t) : ∃ c : Fin r → ℂ,
        ∑ m, c m • u m = (cutMatrix (X := fun _ ↦ q) D ψ).col t := by
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hu ⟨Pi.single t 1, ?_⟩)
      simp
    choose c hc using hcol
    refine ⟨fun m x ↦ u m (e x).1, fun m y ↦ c (e y).2 m, fun x y ↦ ?_⟩
    have h1 := congrFun (hc (e y).2) (e x).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, cutMatrix_apply] at h1
    simp only [mul_comm (u _ _), h1]
    rfl
  · rintro ⟨F, G, hψ⟩
    rcases isEmpty_or_nonempty (V → q) with hq | ⟨⟨z⟩⟩
    · rw [show ψ = 0 from funext fun x ↦ (hq.false x).elim, cutRank_eq_zero_iff.mpr rfl]
      exact Nat.zero_le r
    have hM : cutMatrix (X := fun _ ↦ q) D ψ =
        (Matrix.of fun (x : RegionConfig (fun _ ↦ q) D) m ↦
          F m fun v ↦ if hv : v ∈ D then x ⟨v, hv⟩ else z v) *
        Matrix.of fun m (y : ComplConfig (fun _ ↦ q) D) ↦
          G m fun v ↦ if hv : v ∈ D then z v else y ⟨v, hv⟩ := by
      ext x y
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply, ← hψ, cutMatrix_apply]
      congr 1
      funext v
      by_cases hv : v ∈ D
      · rw [cutEquiv_symm_apply_mem _ _ hv]; simp [hv]
      · rw [cutEquiv_symm_apply_not_mem _ _ hv]; simp [hv]
    rw [cutRank, hM]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans_eq
      (Fintype.card_fin r)

/-- A factorization through any finite index set bounds the cut rank. -/
theorem cutRank_le_card_of_factor [Finite V] [Finite q] {ι : Type*} [Fintype ι]
    (F G : ι → (V → q) → ℂ)
    (h : ∀ x y, ψ (fun v ↦ if v ∈ D then x v else y v) = ∑ m, F m x * G m y) :
    cutRank (X := fun _ ↦ q) D ψ ≤ Fintype.card ι := by
  let e := Fintype.equivFin ι
  exact cutRank_le_iff_exists_factor.mpr ⟨fun m ↦ F (e.symm m), fun m ↦ G (e.symm m),
    fun x y ↦ by rw [h, e.symm.sum_comp fun m ↦ F m x * G m y]⟩

/-- The cut rank is multiplied by at most the local dimension if one site changes sides. -/
theorem cutRank_le_card_mul_of_forall_ne [Finite V] [Fintype q] (ψ : (V → q) → ℂ) (v₀ : V)
    (hD : ∀ v, v ≠ v₀ → (v ∈ D' ↔ v ∈ D)) :
    cutRank (X := fun _ ↦ q) D' ψ ≤ Fintype.card q * cutRank (X := fun _ ↦ q) D ψ := by
  classical
  rcases isEmpty_or_nonempty q with hq | hq
  · rw [show ψ = 0 from funext fun x ↦ (hq.false (x v₀)).elim, cutRank_eq_zero_iff.mpr rfl]
    exact Nat.zero_le _
  by_cases hsame : v₀ ∈ D' ↔ v₀ ∈ D
  · rw [show D' = D from Finset.ext fun v ↦ by
      by_cases hv : v = v₀
      · rwa [hv]
      · exact hD v hv]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨F, G, hψ⟩ := (cutRank_le_iff_exists_factor (D := D) (ψ := ψ)).mp le_rfl
  rw [← Fintype.card_fin (cutRank (X := fun _ ↦ q) D ψ), ← Fintype.card_prod]
  by_cases h₀ : v₀ ∈ D'
  · have h₁ : v₀ ∉ D := fun h₁ ↦ hsame (iff_of_true h₀ h₁)
    refine cutRank_le_card_of_factor (fun m x ↦ (if x v₀ = m.1 then 1 else 0) * F m.2 x)
      (fun m y ↦ G m.2 (Function.update y v₀ m.1)) fun x y ↦ ?_
    have h2 : (fun v ↦ if v ∈ D' then x v else y v) =
        fun v ↦ if v ∈ D then x v else Function.update y v₀ (x v₀) v := by
      funext v
      by_cases hv : v = v₀
      · subst hv; simp [h₀, h₁]
      · simp [hD v hv, hv]
    rw [h2, hψ, Fintype.sum_prod_type]
    simp [ite_mul]
  · have h₁ : v₀ ∈ D := by by_contra h₁; exact hsame (iff_of_false h₀ h₁)
    refine cutRank_le_card_of_factor (fun m x ↦ F m.2 (Function.update x v₀ m.1))
      (fun m y ↦ (if y v₀ = m.1 then 1 else 0) * G m.2 y) fun x y ↦ ?_
    have h2 : (fun v ↦ if v ∈ D' then x v else y v) =
        fun v ↦ if v ∈ D then Function.update x v₀ (y v₀) v else y v := by
      funext v
      by_cases hv : v = v₀
      · subst hv; simp [h₀, h₁]
      · simp [hD v hv, hv]
    rw [h2, hψ, Fintype.sum_prod_type]
    simp [ite_mul, mul_ite]

/-- The entropy of the reduced density matrix of a unit vector is at most the logarithm of the cut
rank. -/
theorem vonNeumannEntropy_regionMatrix_le_log_cutRank [Fintype V] [Fintype q] [DecidableEq q]
    (D : Finset V)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    vonNeumannEntropy (regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) D)
      (regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star ψ) D).isHermitian ≤
        Real.log (cutRank (X := fun _ ↦ q) D ψ) := by
  have htr : (regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) D).trace = 1 := by
    rw [trace_regionMatrix, trace_vecMulVec, dotProduct_comm, hψ]
  rw [← rank_regionState_eq_cutRank (X := fun _ ↦ q) (WithLp.toLp 2 ψ) D]
  exact vonNeumannEntropy_le_log_rank
    (regionMatrix_posSemidef (fun _ : V ↦ q) (posSemidef_vecMulVec_self_star ψ) D) htr

end

/-- **A layer of maps on blocks.** Let `f` and `g` assign to the sites of `V` and `V'` their
blocks, and let the kernel `K w` depend only on the sites in the block `w`. Then the layer does not
increase the rank across a cut between blocks. -/
theorem cutRank_layer_le [Finite V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype W]
    [Finite q] [Fintype p] (S : Finset W) {ψ : (V' → p) → ℂ} (f : V → W) (g : V' → W)
    (hf : ∀ v, v ∈ D ↔ f v ∈ S) {E : Finset V'} (hg : ∀ v, v ∈ E ↔ g v ∈ S)
    (K : W → (V → q) → (V' → p) → ℂ)
    (hK : ∀ w x x' z z', (∀ v, f v = w → x v = x' v) → (∀ v, g v = w → z v = z' v) →
      K w x z = K w x' z') :
    cutRank (X := fun _ ↦ q) D (fun x ↦ ∑ z, (∏ w, K w x z) * ψ z) ≤
      cutRank (X := fun _ ↦ p) E ψ := by
  classical
  obtain ⟨F, G, hψ⟩ := (cutRank_le_iff_exists_factor (D := E) (ψ := ψ)).mp le_rfl
  refine cutRank_le_iff_exists_factor.mpr ?_
  simp only [hf, hg] at hψ ⊢
  rcases isEmpty_or_nonempty (V' → p) with hp | ⟨⟨z₀⟩⟩
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, by simp⟩
  let e := Equiv.piEquivPiSubtypeProd (fun v ↦ g v ∈ S) fun _ ↦ p
  let l (z : {v // g v ∈ S} → p) : V' → p := fun v ↦ if hv : g v ∈ S then z ⟨v, hv⟩ else z₀ v
  let l' (z : {v // g v ∉ S} → p) : V' → p := fun v ↦ if hv : g v ∈ S then z₀ v else z ⟨v, hv⟩
  have he (z : {v // g v ∈ S} → p) (z' : {v // g v ∉ S} → p) :
      e.symm (z, z') = fun v ↦ if g v ∈ S then l z v else l' z' v := by
    funext v
    by_cases hv : g v ∈ S <;> simp [e, l, l', hv]
  refine ⟨fun m x ↦ ∑ z, (∏ w with w ∈ S, K w x (l z)) * F m (l z),
    fun m y ↦ ∑ z, (∏ w with w ∉ S, K w y (l' z)) * G m (l' z), fun x y ↦ ?_⟩
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h1 (z : {v // g v ∈ S} → p) (z' : {v // g v ∉ S} → p) :
      (∏ w, K w (fun v ↦ if f v ∈ S then x v else y v) (e.symm (z, z'))) =
        (∏ w with w ∈ S, K w x (l z)) * ∏ w with w ∉ S, K w y (l' z') := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S), he]
    congr 1
    · refine Finset.prod_congr rfl fun w hw ↦ hK w _ _ _ _ ?_ ?_ <;>
      · rintro v rfl
        simp [(Finset.mem_filter.mp hw).2]
    · refine Finset.prod_congr rfl fun w hw ↦ hK w _ _ _ _ ?_ ?_ <;>
      · rintro v rfl
        simp [(Finset.mem_filter.mp hw).2]
  simp only [h1]
  simp only [Finset.sum_mul_sum]
  simp only [he, hψ, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr rfl fun z' _ ↦ by ring

end ManyBody
