/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import QICLean.ManyBody.Sites.CutMatrix

/-!
# Local linear tests across a physical cut

Take linear combinations of block words on either side of a bipartition.
Concatenation makes their virtual evaluations multiply in physical order,
even for a disconnected cut. After applying the boundary functional, the
resulting matrix factors through a physical coefficient matrix. Its rank
therefore lower-bounds an actual Schmidt rank.
-/

@[expose] public section

noncomputable section

open ManyBody
open scoped Matrix

namespace MPSTensor

variable {d b n m : ℕ} {dim : Fin b → ℕ} {B : (j : Fin b) → MPSTensor d (dim j)}
    {X Y U V : Type}

/-- One square matrix per block of the given family. -/
abbrev BlockMatrices (dim : Fin b → ℕ) := ∀ j, Matrix (Fin (dim j)) (Fin (dim j)) ℂ

/-- Each physical site reads either a row coordinate or a column coordinate. -/
def SeparatedSites (w : U → V → Fin n → Fin d) : Prop :=
  ∀ t, (∀ u v v', w u v t = w u v' t) ∨ (∀ v u u', w u v t = w u' v t)

/-- A virtual matrix tuple for each input pair, obtained by separate linear
combinations on the two sides of a cut. The cut need not be contiguous. -/
def IsCutEvaluation (B : (j : Fin b) → MPSTensor d (dim j)) (n : ℕ)
    (F : X → Y → BlockMatrices dim) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (w : U → V → Fin n → Fin d)
    (f : X → U → ℂ) (g : Y → V → ℂ), SeparatedSites w ∧
    ∀ x y, F x y = ∑ u, ∑ v, (f x u * g y v) • wordTuple B n (w u v)

/-- Reading each site from just one side obtains a submatrix of a genuine cut,
possibly with repeated rows or columns. -/
theorem SeparatedSites.exists_cutRank_ge [Finite U] [Finite V]
    {w : U → V → Fin n → Fin d} (hw : SeparatedSites w) (ψ : (Fin n → Fin d) → ℂ) :
    ∃ S : Finset (Fin n), (Matrix.of fun u v ↦ ψ (w u v)).rank ≤ cutRank S ψ := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  let M := Matrix.of fun u v ↦ ψ (w u v)
  rcases isEmpty_or_nonempty U with h | hU
  · exact ⟨∅, M.rank_le_card_height.trans (by simp)⟩
  rcases isEmpty_or_nonempty V with h | hV
  · exact ⟨∅, M.rank_le_card_width.trans (by simp)⟩
  obtain ⟨u₀⟩ := hU
  obtain ⟨v₀⟩ := hV
  let S := Finset.univ.filter fun t ↦ ∀ u v v', w u v t = w u v' t
  let L := fun u ↦ (cutEquiv _ S (w u v₀)).1
  let R := fun v ↦ (cutEquiv _ S (w u₀ v)).2
  have he : M = (cutMatrix S ψ).submatrix L R := by
    ext u v
    have hL : L u = (cutEquiv _ S (w u v)).1 := by
      funext t
      exact (Finset.mem_filter.mp t.property).2 u v₀ v
    have hR : R v = (cutEquiv _ S (w u v)).2 := by
      funext t
      exact (hw t).resolve_left (fun h ↦ t.property (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩)) v u₀ u
    rw [Matrix.submatrix_apply, hL, hR, cutMatrix_cutEquiv]
    rfl
  refine ⟨S, ?_⟩
  change M.rank ≤ _
  rw [he]
  exact Matrix.rank_submatrix_le_of_finite_width _ _ _

namespace IsCutEvaluation

/-- A block selected on the row side can range over the full homogeneous word span. -/
theorem left (F : X → BlockMatrices dim)
    (hF : ∀ x, F x ∈ Submodule.span ℂ (Set.range (wordTuple B n))) :
    IsCutEvaluation B n (fun x (_ : Y) ↦ F x) := by
  choose f hf using fun x ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hF x)
  refine ⟨_, Unit, inferInstance, inferInstance, fun u _ ↦ u, f, fun _ _ ↦ 1,
    fun _ ↦ Or.inl (fun _ _ _ ↦ rfl), ?_⟩
  intro x y
  simpa using (hf x).symm

/-- A block selected on the column side. -/
theorem right (G : Y → BlockMatrices dim)
    (hG : ∀ y, G y ∈ Submodule.span ℂ (Set.range (wordTuple B n))) :
    IsCutEvaluation B n (fun (_ : X) y ↦ G y) := by
  choose g hg using fun y ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hG y)
  refine ⟨Unit, _, inferInstance, inferInstance, fun _ v ↦ v, fun _ _ ↦ 1, g,
    fun _ ↦ Or.inr (fun _ _ _ ↦ rfl), ?_⟩
  intro x y
  simpa using (hg y).symm

/-- Select inputs independently on the two sides. -/
theorem reindex {F : X → Y → BlockMatrices dim} (hF : IsCutEvaluation B n F)
    (p : U → X) (q : V → Y) : IsCutEvaluation B n (fun u v ↦ F (p u) (q v)) := by
  obtain ⟨I, J, a, b, w, f, g, hw, he⟩ := hF
  exact ⟨I, J, a, b, w, f ∘ p, g ∘ q, hw, fun u v ↦ he _ _⟩

/-- Concatenating disjoint blocks composes their matrices in physical order. -/
theorem mul {F G : X → Y → BlockMatrices dim} (hF : IsCutEvaluation B n F)
    (hG : IsCutEvaluation B m G) :
    IsCutEvaluation B (n + m) (fun x y ↦ F x y * G x y) := by
  obtain ⟨U, V, _, _, w, f, g, hw, he⟩ := hF
  obtain ⟨I, J, _, _, z, a, b, hz, he'⟩ := hG
  refine ⟨U × I, V × J, inferInstance, inferInstance,
    fun u v ↦ Fin.append (w u.1 v.1) (z u.2 v.2),
    fun x u ↦ f x u.1 * a x u.2, fun y v ↦ g y v.1 * b y v.2, ?_, ?_⟩
  · intro t
    refine Fin.addCases (fun s ↦ ?_) (fun s ↦ ?_) t
    · simp only [Fin.append_left]
      exact (hw s).imp (fun h _ _ _ ↦ h _ _ _) (fun h _ _ _ ↦ h _ _ _)
    · simp only [Fin.append_right]
      exact (hz s).imp (fun h _ _ _ ↦ h _ _ _) (fun h _ _ _ ↦ h _ _ _)
  · intro x y
    dsimp only
    rw [he, he']
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_mul_mul_comm]
    funext k
    simp only [Pi.smul_apply, Pi.mul_apply, wordTuple, List.ofFn_fin_append, Kraus.evalWord_append]

/-- Applying any linear boundary to a two-sided test can only lower the rank
across its physical cut. -/
theorem exists_cutRank_ge [Finite X] [Finite Y] {F : X → Y → BlockMatrices dim}
    (hF : IsCutEvaluation B n F) (τ : BlockMatrices dim →ₗ[ℂ] ℂ) :
    ∃ S : Finset (Fin n), (Matrix.of fun x y ↦ τ (F x y)).rank ≤
      cutRank S (fun σ ↦ τ (wordTuple B n σ)) := by
  obtain ⟨U, V, _, _, w, f, g, hw, he⟩ := hF
  obtain ⟨S, hS⟩ := hw.exists_cutRank_ge (fun σ ↦ τ (wordTuple B n σ))
  let M := Matrix.of fun u v ↦ τ (wordTuple B n (w u v))
  have heq : (Matrix.of fun x y ↦ τ (F x y)) =
      Matrix.of f * (M * (Matrix.of g)ᵀ) := by
    ext x y
    simp only [he, map_sum, map_smul, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      M, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨S, ?_⟩
  rw [heq]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans hS)

end IsCutEvaluation

end MPSTensor
