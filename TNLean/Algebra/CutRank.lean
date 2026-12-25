/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.Entropy
public import QICLean.ManyBody.Sites.RegionMatrix
import QICLean.Algebra.Matrix.MatrixAux

/-!
# The rank of a state across a cut

Let `ψ` be a vector on the sites `V` with local index set `q`, and let `S` be a set of sites. We say
that the cut rank is at most `r` if the amplitudes factor through an index set of at most `r`
elements across the cut between `S` and its complement. This bounds the rank of the reduced density
matrix of `S` by `r` and its entropy by `log r`. The bound is multiplied by the local dimension if
one site changes sides, and it does not change under a layer of maps that act on blocks of sites,
each inside `S` or outside `S`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace ManyBody

variable {V W V' q p : Type*}

/-- The amplitudes factor through an index set of at most `r` elements across the cut between `S`
and its complement. -/
def HasCutRankLE (ψ : (V → q) → ℂ) (S : V → Prop) [DecidablePred S] (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F G : ι → (V → q) → ℂ), Fintype.card ι ≤ r ∧
    ∀ x y, ψ (fun v ↦ if S v then x v else y v) = ∑ m, F m x * G m y

namespace HasCutRankLE

variable {ψ : (V → q) → ℂ} {S S' : V → Prop} [DecidablePred S] [DecidablePred S'] {r r' : ℕ}

theorem mono (h : HasCutRankLE ψ S r) (hr : r ≤ r') : HasCutRankLE ψ S r' := by
  obtain ⟨ι, _, F, G, hc, hψ⟩ := h
  exact ⟨ι, inferInstance, F, G, hc.trans hr, hψ⟩

theorem congr (h : HasCutRankLE ψ S r) (hS : ∀ v, S v ↔ S' v) : HasCutRankLE ψ S' r := by
  obtain ⟨ι, _, F, G, hc, hψ⟩ := h
  exact ⟨ι, inferInstance, F, G, hc, fun x y ↦ by simpa only [hS] using hψ x y⟩

/-- Nothing is cut off by the empty set. -/
theorem of_forall_not (ψ : (V → q) → ℂ) (hS : ∀ v, ¬S v) : HasCutRankLE ψ S 1 :=
  ⟨Unit, inferInstance, fun _ _ ↦ 1, fun _ y ↦ ψ y, by simp, by simp [hS]⟩

/-- The bound is multiplied by the local dimension if one site changes sides. -/
theorem move [Fintype q] (h : HasCutRankLE ψ S r) (v₀ : V)
    (hS : ∀ v, v ≠ v₀ → (S v ↔ S' v)) : HasCutRankLE ψ S' (Fintype.card q * r) := by
  classical
  rcases isEmpty_or_nonempty q with hq | hq
  · exact ⟨Empty, inferInstance, fun _ _ ↦ 0, fun _ _ ↦ 0, by simp, fun x ↦ (hq.false (x v₀)).elim⟩
  by_cases hsame : S v₀ ↔ S' v₀
  · refine (h.congr fun v ↦ ?_).mono (Nat.le_mul_of_pos_left r Fintype.card_pos)
    by_cases hv : v = v₀
    · rwa [hv]
    · exact hS v hv
  obtain ⟨ι, _, F, G, hc, hψ⟩ := h
  let e := Fintype.equivFin q
  by_cases h₀ : S' v₀
  · have h₁ : ¬S v₀ := fun h₁ ↦ hsame (iff_of_true h₁ h₀)
    refine ⟨Fin (Fintype.card q) × ι, inferInstance,
      fun m x ↦ (if x v₀ = e.symm m.1 then 1 else 0) * F m.2 x,
      fun m y ↦ G m.2 (Function.update y v₀ (e.symm m.1)), ?_, fun x y ↦ ?_⟩
    · simpa using Nat.mul_le_mul_left _ hc
    · have h2 : (fun v ↦ if S' v then x v else y v) =
          fun v ↦ if S v then x v else Function.update y v₀ (x v₀) v := by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp [h₀, h₁]
        · simp [hS v hv, hv]
      rw [h2, hψ, Fintype.sum_prod_type, ← e.sum_comp]
      simp [ite_mul]
  · have h₁ : S v₀ := by by_contra h₁; exact hsame (iff_of_false h₁ h₀)
    refine ⟨Fin (Fintype.card q) × ι, inferInstance,
      fun m x ↦ F m.2 (Function.update x v₀ (e.symm m.1)),
      fun m y ↦ (if y v₀ = e.symm m.1 then 1 else 0) * G m.2 y, ?_, fun x y ↦ ?_⟩
    · simpa using Nat.mul_le_mul_left _ hc
    · have h2 : (fun v ↦ if S' v then x v else y v) =
          fun v ↦ if S v then Function.update x v₀ (y v₀) v else y v := by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp [h₀, h₁]
        · simp [hS v hv, hv]
      rw [h2, hψ, Fintype.sum_prod_type, ← e.sum_comp]
      simp [ite_mul, mul_ite]

/-- **A layer of maps on blocks.** Let `f` and `g` assign to the sites of `V` and `V'` their
blocks, and let the kernel `K w` depend only on the sites in the block `w`. Then the layer does not
increase the rank across a cut between blocks. -/
theorem layer [Fintype V'] [DecidableEq V'] [Fintype W] [Fintype p] {ψ : (V' → p) → ℂ}
    {S : W → Prop} [DecidablePred S] (f : V → W) (g : V' → W) (K : W → (V → q) → (V' → p) → ℂ)
    (hK : ∀ w x x' z z', (∀ v, f v = w → x v = x' v) → (∀ v, g v = w → z v = z' v) →
      K w x z = K w x' z')
    (h : HasCutRankLE ψ (fun v ↦ S (g v)) r) :
    HasCutRankLE (fun x ↦ ∑ z, (∏ w, K w x z) * ψ z) (fun v ↦ S (f v)) r := by
  rcases isEmpty_or_nonempty (V' → p) with hp | ⟨⟨z₀⟩⟩
  · exact ⟨Empty, inferInstance, fun _ _ ↦ 0, fun _ _ ↦ 0, by simp, by simp⟩
  obtain ⟨ι, _, F, G, hc, hψ⟩ := h
  let e := Equiv.piEquivPiSubtypeProd (fun v ↦ S (g v)) fun _ ↦ p
  let l (z : {v // S (g v)} → p) : V' → p := fun v ↦ if hv : S (g v) then z ⟨v, hv⟩ else z₀ v
  let l' (z : {v // ¬S (g v)} → p) : V' → p := fun v ↦ if hv : S (g v) then z₀ v else z ⟨v, hv⟩
  have he (z : {v // S (g v)} → p) (z' : {v // ¬S (g v)} → p) :
      e.symm (z, z') = fun v ↦ if S (g v) then l z v else l' z' v := by
    funext v
    by_cases hv : S (g v) <;> simp [e, l, l', hv]
  refine ⟨ι, inferInstance, fun m x ↦ ∑ z, (∏ w with S w, K w x (l z)) * F m (l z),
    fun m y ↦ ∑ z, (∏ w with ¬S w, K w y (l' z)) * G m (l' z), hc, fun x y ↦ ?_⟩
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h1 (z : {v // S (g v)} → p) (z' : {v // ¬S (g v)} → p) :
      (∏ w, K w (fun v ↦ if S (f v) then x v else y v) (e.symm (z, z'))) =
        (∏ w with S w, K w x (l z)) * ∏ w with ¬S w, K w y (l' z') := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ S, he]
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

/-- Any state on `n` sites with local dimension `k` factors through `k ^ n` elements. -/
theorem of_card [Fintype V] [Fintype q] (ψ : (V → q) → ℂ)
    (S : V → Prop) [DecidablePred S] :
    HasCutRankLE ψ S (Fintype.card q ^ Fintype.card V) := by
  classical
  let e := Fintype.equivFin (V → q)
  refine ⟨Fin (Fintype.card (V → q)), inferInstance, fun m x ↦ if x = e.symm m then 1 else 0,
    fun m y ↦ ψ fun v ↦ if S v then e.symm m v else y v, by simp, fun x y ↦ ?_⟩
  rw [← e.sum_comp]
  simp [ite_mul]

/-- The rank of the reduced density matrix of a pure state. -/
theorem rank_regionMatrix_le [Fintype V] [DecidableEq V] [Fintype q] {R : Finset V}
    (h : HasCutRankLE ψ (· ∈ R) r) :
    (regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) R).rank ≤ r := by
  obtain ⟨ι, _, F, G, hc, hψ⟩ := h
  let e := cutEquiv (fun _ : V ↦ q) R
  have h1 : regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) R =
      (Matrix.of fun x y ↦ ψ (e.symm (x, y))) * (Matrix.of fun x y ↦ ψ (e.symm (x, y)))ᴴ := by
    ext x x'
    simp [regionMatrix_apply, Matrix.mul_apply, vecMulVec_apply, e]
  rw [h1, Matrix.rank_self_mul_conjTranspose]
  rcases isEmpty_or_nonempty (V → q) with hq | ⟨⟨z⟩⟩
  · rw [show Matrix.of (fun x y ↦ ψ (e.symm (x, y))) = 0 from
      Matrix.ext fun x y ↦ (hq.false (e.symm (x, y))).elim, Matrix.rank_zero]
    exact Nat.zero_le r
  have hM : Matrix.of (fun x y ↦ ψ (e.symm (x, y))) =
      (Matrix.of fun (x : RegionConfig (fun _ ↦ q) R) m ↦
        F m fun v ↦ if hv : v ∈ R then x ⟨v, hv⟩ else z v) *
      Matrix.of fun m (y : ComplConfig (fun _ ↦ q) R) ↦
        G m fun v ↦ if hv : v ∈ R then z v else y ⟨v, hv⟩ := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, ← hψ]
    congr 1
    funext v
    by_cases hv : v ∈ R <;> simp [hv, e, cutEquiv]
  rw [hM]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)).trans hc

/-- The entropy of the reduced density matrix of a unit vector is at most `log r`. -/
theorem vonNeumannEntropy_le [Fintype V] [DecidableEq V] [Fintype q] [DecidableEq q]
    {R : Finset V} (h : HasCutRankLE ψ (· ∈ R) r) (hψ : star ψ ⬝ᵥ ψ = 1) :
    vonNeumannEntropy (regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) R)
      (regionMatrix_posSemidef _ (posSemidef_vecMulVec_self_star ψ) R).isHermitian ≤
        Real.log r := by
  have hpos := regionMatrix_posSemidef (fun _ : V ↦ q) (posSemidef_vecMulVec_self_star ψ) R
  have htr : (regionMatrix (β := fun _ ↦ q) (vecMulVec ψ (star ψ)) R).trace = 1 := by
    rw [trace_regionMatrix, trace_vecMulVec, dotProduct_comm, hψ]
  exact (vonNeumannEntropy_le_log_rank hpos htr).trans <|
    Real.log_le_log (by exact_mod_cast hpos.rank_pos_of_trace_one htr)
      (by exact_mod_cast h.rank_regionMatrix_le)

end HasCutRankLE

end ManyBody
