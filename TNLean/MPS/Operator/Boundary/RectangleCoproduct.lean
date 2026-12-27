/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.BoundaryPairing
public import TNLean.MPS.Operator.Boundary.RectangleRank
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Stacking on the simultaneous image of open MPO rectangles

For a family of marked coefficient vectors, a length-independent product of
all dual boundary operators is equivalent to a linear coproduct splitting the
intermediate physical index. On the simultaneous image of an MPO, all such
products exist even if the rectangle rank is unbounded. The resulting
coproduct is uniquely determined, coassociative and multiplicative.

The positive-word version has no prescribed unit or counit. Compare
Molnár et al., arXiv:2204.05940, Definition 4.1 and Section 4.1.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d D : ℕ}

section Duality

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (u : ∀ i, Site d i → V)

/-- Splitting the physical index of a marked word into a stack of two. -/
def IsStackCoproduct (δ : V →ₗ[ℂ] V ⊗[ℂ] V) : Prop :=
  ∀ i (σ τ : Fin (i + 1) → Fin d), δ (u i (σ, τ)) =
    ∑ ρ : Fin (i + 1) → Fin d, u i (σ, ρ) ⊗ₜ[ℂ] u i (ρ, τ)

/-- Multiplication of boundary operators at all lengths with a single
output functional for each pair of input functionals. -/
def IsStackClosed : Prop :=
  ∀ f g : Dual ℂ V, ∃ h : Dual ℂ V, ∀ i (σ τ : Fin (i + 1) → Fin d),
    h (u i (σ, τ)) = ∑ ρ : Fin (i + 1) → Fin d, f (u i (σ, ρ)) * g (u i (ρ, τ))

private theorem exists_stackCoproduct_iff_pairs {ι : Type} {f : ι → Dual ℂ V}
    (hf : ∀ x, (∀ i, f i x = 0) → x = 0) :
    (∃ δ, IsStackCoproduct u δ) ↔
      ∀ a b, ∃ h : Dual ℂ V, ∀ i (σ τ : Fin (i + 1) → Fin d),
        h (u i (σ, τ)) = ∑ ρ : Fin (i + 1) → Fin d, f a (u i (σ, ρ)) * f b (u i (ρ, τ)) := by
  let t (x : (i : ℕ) × Site d i) :=
    ∑ ρ : Fin (x.1 + 1) → Fin d, u x.1 (x.2.1, ρ) ⊗ₜ[ℂ] u x.1 (ρ, x.2.2)
  simpa only [t, IsStackCoproduct, Sigma.forall, Prod.forall, map_sum,
    TensorProduct.dualDistrib_apply] using
    exists_tensorMap_iff_boundary_pairs (fun x : (i : ℕ) × Site d i ↦ u x.1 x.2) t hf hf

/-- A marked family admits a stacking coproduct exactly when its boundary
operators are closed under simultaneous products. -/
theorem exists_stackCoproduct_iff :
    (∃ δ, IsStackCoproduct u δ) ↔ IsStackClosed u :=
  exists_stackCoproduct_iff_pairs u (f := id)
    fun x ↦ (Module.forall_dual_apply_eq_zero_iff ℂ x).mp

end Duality

variable (M : MPOTensor d D)

/-- A word with its value retained on every positive stack. -/
def mark (i : ℕ) (x : Site d i) : imageAlgebra M :=
  ⟨stackWord M x, stackWord_mem M x⟩

/-- Read a single matrix entry on a chosen stack. -/
def boundary {j : ℕ} (y : Edge D j) : Dual ℂ (imageAlgebra M) where
  toFun f := f.val j y.1 y.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Appending one layer contracts one intermediate physical configuration. -/
theorem stack_entry_succ (i l : ℕ) (σ τ : Fin i → Fin d)
    (a b : Fin (D ^ l)) (c e : Fin D) :
    evalWord (stackedTensor M (l + 1)) (List.ofFn σ) (List.ofFn τ)
        (finProdFinEquiv (a, c)) (finProdFinEquiv (b, e)) =
      ∑ ρ : Fin i → Fin d,
        evalWord (stackedTensor M l) (List.ofFn σ) (List.ofFn ρ) a b *
        evalWord M (List.ofFn ρ) (List.ofFn τ) c e := by
  change evalWord (mulTensor (stackedTensor M l) M) (List.ofFn σ) (List.ofFn τ)
    (finProdFinEquiv (a, c)) (finProdFinEquiv (b, e)) = _
  rw [evalWord_mulTensor]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply]

/-- The empty stack reads the diagonal physical coefficient. -/
theorem empty_stack {i : ℕ} (σ τ : Fin i → Fin d) :
    evalWord (stackedTensor M 0) (List.ofFn σ) (List.ofFn τ) 0 0 =
      if σ = τ then 1 else 0 := by
  have h := congrArg (fun A ↦ A σ τ) (mpo_idTensor d i)
  simpa only [stackedTensor, mpo_apply, mpoMatrixEntry, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_one, Matrix.one_apply] using! h

/-- Stacking two exposed bond entries gives a single entry at every
physical length, including the empty word and the empty stack. -/
theorem stack_entry_product {j l : ℕ} (a b : Fin (D ^ j)) (c e : Fin (D ^ l)) :
    ∃ u v : Fin (D ^ (j + l)), ∀ i (σ τ : Fin i → Fin d),
      evalWord (stackedTensor M (j + l)) (List.ofFn σ) (List.ofFn τ) u v =
        ∑ ρ : Fin i → Fin d, evalWord (stackedTensor M j) (List.ofFn σ) (List.ofFn ρ) a b *
          evalWord (stackedTensor M l) (List.ofFn ρ) (List.ofFn τ) c e := by
  induction l with
  | zero =>
    refine ⟨a, b, ?_⟩
    intro i σ τ
    have h (ρ : Fin i → Fin d) :
        evalWord (stackedTensor M 0) (List.ofFn ρ) (List.ofFn τ) c e =
          if ρ = τ then 1 else 0 := by
      rw [show c = 0 from Subsingleton.elim (α := Fin 1) c 0,
        show e = 0 from Subsingleton.elim (α := Fin 1) e 0]
      exact empty_stack M ρ τ
    trans ∑ ρ : Fin i → Fin d,
        evalWord (stackedTensor M j) (List.ofFn σ) (List.ofFn ρ) a b * if ρ = τ then 1 else 0
    · simp
    · exact Finset.sum_congr rfl fun ρ _ ↦ congrArg (_ * ·) (h ρ).symm
  | succ l ih =>
    obtain ⟨⟨c', f⟩, rfl⟩ := (@finProdFinEquiv (D ^ l) D).surjective c
    obtain ⟨⟨e', g⟩, rfl⟩ := (@finProdFinEquiv (D ^ l) D).surjective e
    obtain ⟨u, v, h⟩ := ih c' e'
    refine ⟨finProdFinEquiv (u, f), finProdFinEquiv (v, g), ?_⟩
    intro i σ τ
    refine (stack_entry_succ M i (j + l) σ τ u v f g).trans ?_
    have h' (ρ : Fin i → Fin d) := stack_entry_succ M i l ρ τ c' e' f g
    simp only [h', h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

private def extend {j : ℕ} (w : Edge D j) (c e : Fin D) : Edge D (j + 1) :=
  (finProdFinEquiv (w.1, c), finProdFinEquiv (w.2, e))

private theorem step_mark (i : ℕ) (σ τ : Fin (i + 1) → Fin d)
    {j : ℕ} (w : Edge D j) (c e : Fin D) :
    boundary M (extend w c e) (mark M i (σ, τ)) =
      ∑ ρ : Fin (i + 1) → Fin d, boundary M w (mark M i (σ, ρ)) *
        evalWord M (List.ofFn ρ) (List.ofFn τ) c e :=
  stack_entry_succ M (i + 1) (j + 1) σ τ w.1 w.2 c e

private def singleEdge (c e : Fin D) : Edge D 0 :=
  (finProdFinEquiv ((0 : Fin 1), c), finProdFinEquiv ((0 : Fin 1), e))

private theorem edge_one (y : Edge D 0) : ∃ c e, y = singleEdge c e := by
  obtain ⟨⟨a, c⟩, ha⟩ := (@finProdFinEquiv 1 D).surjective y.1
  obtain ⟨⟨b, e⟩, hb⟩ := (@finProdFinEquiv 1 D).surjective y.2
  rw [Subsingleton.elim a 0] at ha
  rw [Subsingleton.elim b 0] at hb
  exact ⟨c, e, Prod.ext ha.symm hb.symm⟩

private theorem edge_succ {j : ℕ} (y : Edge D (j + 1)) :
    ∃ w : Edge D j, ∃ c e, y = extend w c e := by
  obtain ⟨⟨a, c⟩, ha⟩ := (@finProdFinEquiv (D ^ (j + 1)) D).surjective y.1
  obtain ⟨⟨b, e⟩, hb⟩ := (@finProdFinEquiv (D ^ (j + 1)) D).surjective y.2
  exact ⟨(a, b), c, e, Prod.ext ha.symm hb.symm⟩

private theorem single_mark (i : ℕ) (σ τ : Fin (i + 1) → Fin d) (c e : Fin D) :
    boundary M (singleEdge c e) (mark M i (σ, τ)) =
      evalWord M (List.ofFn σ) (List.ofFn τ) c e := by
  simpa only [empty_stack, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] using! stack_entry_succ M (i + 1) 0 σ τ 0 0 c e

/-- Every product of two exposed stack entries is another exposed entry,
with the same output label at every chain length. -/
theorem boundary_product {j l : ℕ} (y : Edge D j) (z : Edge D l) :
    ∃ w : Edge D (j + 1 + l), ∀ i (σ τ : Fin (i + 1) → Fin d),
      boundary M w (mark M i (σ, τ)) =
        ∑ ρ : Fin (i + 1) → Fin d, boundary M y (mark M i (σ, ρ)) *
          boundary M z (mark M i (ρ, τ)) := by
  obtain ⟨a, b, h⟩ := stack_entry_product M y.1 y.2 z.1 z.2
  exact ⟨(a, b), fun i σ τ ↦ h (i + 1) σ τ⟩

/-- The dual boundary operations on the simultaneous image multiply at
all lengths. A single original layer need not have this property. -/
theorem mark_stackClosed : IsStackClosed (mark M) := by
  let f : ((j : ℕ) × Edge D j) → Dual ℂ (imageAlgebra M) := fun y ↦ boundary M y.2
  have hf (x : imageAlgebra M) (hx : ∀ i, f i x = 0) : x = 0 := by
    apply Subtype.ext
    ext j a b
    exact hx ⟨j, a, b⟩
  apply (exists_stackCoproduct_iff _).mp
  apply (exists_stackCoproduct_iff_pairs _ hf).mpr
  rintro ⟨j, y⟩ ⟨l, z⟩
  obtain ⟨w, hw⟩ := boundary_product M y z
  exact ⟨boundary M w, hw⟩

private theorem mark_span :
    span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ mark M x.1 x.2) = ⊤ := by
  apply Submodule.map_injective_of_injective (imageAlgebra M).toSubmodule.injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top]
  rw [← Set.range_comp]
  rfl

/-- Multiplication in the simultaneous image concatenates both physical
configurations, with the first word to the left of the second. -/
theorem mark_mul (i j : ℕ) (σ τ : Fin (i + 1) → Fin d) (υ ω : Fin (j + 1) → Fin d) :
    mark M i (σ, τ) * mark M j (υ, ω) =
      mark M (i + 1 + j) (Fin.append (m := i + 1) (n := j + 1) σ υ,
        Fin.append (m := i + 1) (n := j + 1) τ ω) := by
  apply Subtype.ext
  change stackWord M (i := i) (σ, τ) * stackWord M (i := j) (υ, ω) =
    stackWord M (i := i + 1 + j) _
  funext l
  simp only [Pi.mul_apply, stackWord, List.ofFn_fin_append]
  rw [evalWord_append _ _ _ _ _ (by simp)]

variable {M}
  {δ : imageAlgebra M →ₗ[ℂ] imageAlgebra M ⊗[ℂ] imageAlgebra M}

/-- Cutting into three operators is independent of the order of the cuts. -/
theorem IsStackCoproduct.coassoc (hδ : IsStackCoproduct (mark M) δ) :
    (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ δ.rTensor _ ∘ₗ δ = δ.lTensor _ ∘ₗ δ := by
  apply LinearMap.ext_on_range (mark_span M)
  rintro ⟨i, σ, τ⟩
  unfold IsStackCoproduct at hδ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hδ, map_sum,
    LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.assoc_tmul]
  rw [Finset.sum_comm]

/-- Splitting the intermediate physical configuration at a cut factorizes
the contraction into a product of contractions. -/
theorem contract_append {V W : Type}
    [NonUnitalRing V] [Module ℂ V] [SMulCommClass ℂ V V] [IsScalarTower ℂ V V]
    [NonUnitalRing W] [Module ℂ W] [SMulCommClass ℂ W W] [IsScalarTower ℂ W W]
    {m n : ℕ} (a : (Fin m → Fin d) → V) (b : (Fin n → Fin d) → V)
    (c : (Fin m → Fin d) → W) (e : (Fin n → Fin d) → W)
    (f : (Fin (m + n) → Fin d) → V) (g : (Fin (m + n) → Fin d) → W)
    (hf : ∀ μ ν, a μ * b ν = f (Fin.append (m := m) (n := n) μ ν))
    (hg : ∀ μ ν, c μ * e ν = g (Fin.append (m := m) (n := n) μ ν)) :
    ∑ ρ, f ρ ⊗ₜ[ℂ] g ρ =
      (∑ μ, a μ ⊗ₜ[ℂ] c μ) * ∑ ν, b ν ⊗ₜ[ℂ] e ν := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, hf, hg]
  rfl

/-- Splitting the physical configuration at a cut commutes with stacking. -/
theorem IsStackCoproduct.map_mul (hδ : IsStackCoproduct (mark M) δ) :
    ∀ x y, δ (x * y) = δ x * δ y := by
  apply (LinearMap.map_mul_iff δ).mpr
  apply LinearMap.ext_on_range (mark_span M)
  rintro ⟨i, σ, τ⟩
  apply LinearMap.ext_on_range (mark_span M)
  rintro ⟨j, υ, ω⟩
  change δ (mark M i (σ, τ) * mark M j (υ, ω)) =
    δ (mark M i (σ, τ)) * δ (mark M j (υ, ω))
  rw [mark_mul, hδ, hδ, hδ]
  exact contract_append _ _ _ _ _ _
    (fun μ ν ↦ mark_mul M i j σ μ υ ν) (fun μ ν ↦ mark_mul M i j μ τ ν ω)

/-- On all simultaneous stack coefficients, the coproduct always exists
and is unique. The finite rank test decides when its carrier is finite-dimensional. -/
theorem existsUnique_stackCoproduct (M : MPOTensor d D) :
    ∃! δ, IsStackCoproduct (mark M) δ := by
  obtain ⟨δ, hδ⟩ := (exists_stackCoproduct_iff _).mpr (mark_stackClosed M)
  refine ⟨δ, hδ, fun γ hγ ↦ ?_⟩
  apply LinearMap.ext_on_range (mark_span M)
  rintro ⟨i, σ, τ⟩
  exact (hγ i σ τ).trans (hδ i σ τ).symm

/-! ### Comparing arbitrary open realizations -/

section Comparison

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {u : ∀ i, Site d i → V} {γ : V →ₗ[ℂ] V ⊗[ℂ] V}

/-- Each original one-layer boundary entry can be read by a fixed functional
on the marked vectors at every positive length. Matrix units suffice since
the left and right endpoints enter bilinearly. -/
def ReadsBoundaries (M : MPOTensor d D) (u : ∀ i, Site d i → V) : Prop :=
  ∀ a b : Fin D, ∃ f : Dual ℂ V, ∀ i (σ τ : Fin (i + 1) → Fin d),
    f (u i (σ, τ)) = evalWord M (List.ofFn σ) (List.ofFn τ) a b

/-- The simultaneous image reads all original open boundaries. -/
theorem readsBoundaries_mark (M : MPOTensor d D) : ReadsBoundaries M (mark M) :=
  fun a b ↦ ⟨boundary M (singleEdge a b), fun i σ τ ↦ single_mark M i σ τ a b⟩

private theorem reads_all_stacks (hu : ReadsBoundaries M u) (hγ : IsStackCoproduct u γ)
    (j : ℕ) (y : Edge D j) :
    ∃ f : Dual ℂ V, ∀ i (σ τ : Fin (i + 1) → Fin d),
      f (u i (σ, τ)) = boundary M y (mark M i (σ, τ)) := by
  induction j with
  | zero =>
    obtain ⟨c, e, hy⟩ := edge_one y
    obtain ⟨g, hg⟩ := hu c e
    rw [hy]
    exact ⟨g, fun i σ τ ↦ (hg i σ τ).trans (single_mark M i σ τ c e).symm⟩
  | succ j ih =>
    obtain ⟨v, c, e, hy⟩ := edge_succ y
    obtain ⟨f, hf⟩ := ih v
    obtain ⟨g, hg⟩ := hu c e
    refine ⟨(TensorProduct.dualDistrib ℂ V V (f ⊗ₜ[ℂ] g)).comp γ, ?_⟩
    intro i σ τ
    rw [hy, step_mark, LinearMap.comp_apply, hγ]
    simp only [map_sum, TensorProduct.dualDistrib_apply, hf, hg]

private theorem exists_stackReader (hu : ReadsBoundaries M u) (hγ : IsStackCoproduct u γ) :
    ∃ R : V →ₗ[ℂ] Stacks D, ∀ i x, R (u i x) = stackWord M x := by
  choose f hf using reads_all_stacks hu hγ
  let R : V →ₗ[ℂ] Stacks D := {
    toFun v j := Matrix.of fun a b ↦ f j (a, b) v
    map_add' v w := by ext; simp
    map_smul' c v := by ext; simp }
  refine ⟨R, ?_⟩
  rintro i ⟨σ, τ⟩
  ext j a b
  exact hf j (a, b) i σ τ

/-- **Lower bound without any generation assumption.** Recovering just the
original open tensor and having a stacking coproduct forces the dimension to
dominate the rank of every open rectangle. -/
theorem ReadsBoundaries.rank_le [FiniteDimensional ℂ V]
    (hu : ReadsBoundaries M u) (hγ : IsStackCoproduct u γ) (n m : ℕ) :
    rank M n m ≤ finrank ℂ V := by
  obtain ⟨R, hR⟩ := exists_stackReader hu hγ
  rw [rank, ← Matrix.finrank_span_range_row]
  refine le_trans (Submodule.finrank_mono ?_) ((observe m ∘ₗ R).finrank_range_le)
  refine span_le.mpr ?_
  rintro _ ⟨⟨i, x⟩, rfl⟩
  exact ⟨u i x, by rw [LinearMap.comp_apply, hR]; rfl⟩

/-- **Universal open-boundary quotient.** Every spanning realization that
recovers one-layer boundary entries and stacks admits exactly one map onto
the simultaneous image sending each marked word to itself. No finiteness or
semisimplicity of the realization is required. -/
theorem ReadsBoundaries.existsUnique_quotient
    (hu : ReadsBoundaries M u) (hγ : IsStackCoproduct u γ)
    (hs : span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ u x.1 x.2) = ⊤) :
    ∃! q : V →ₗ[ℂ] imageAlgebra M,
      Function.Surjective q ∧ ∀ i x, q (u i x) = mark M i x := by
  obtain ⟨R, hR⟩ := exists_stackReader hu hγ
  have mem (v : V) : R v ∈ (imageAlgebra M).toSubmodule := by
    have hv : v ∈ span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ u x.1 x.2) := by
      rw [hs]
      trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hy
      rw [hR]
      exact stackWord_mem M x
    | zero => simp
    | add _ _ _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c _ _ hv => rw [map_smul]; exact (imageAlgebra M).toSubmodule.smul_mem c hv
  let q : V →ₗ[ℂ] imageAlgebra M := R.codRestrict _ mem
  have hq (i : ℕ) (x : Site d i) : q (u i x) = mark M i x := Subtype.ext (hR i x)
  refine ⟨q, ⟨?_, hq⟩, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← mark_span M]
    refine span_le.mpr ?_
    rintro _ ⟨⟨i, x⟩, rfl⟩
    exact ⟨u i x, hq i x⟩
  · rintro q' ⟨_, hq'⟩
    exact LinearMap.ext_on_range hs fun ⟨i, x⟩ ↦ (hq' i x).trans (hq i x).symm

/-- The canonical comparison carries the entire stacking coproduct. -/
theorem quotient_comul (hγ : IsStackCoproduct u γ) (hδ : IsStackCoproduct (mark M) δ)
    (hs : span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ u x.1 x.2) = ⊤)
    {q : V →ₗ[ℂ] imageAlgebra M} (hq : ∀ i x, q (u i x) = mark M i x) :
    TensorProduct.map q q ∘ₗ γ = δ ∘ₗ q := by
  apply LinearMap.ext_on_range hs
  rintro ⟨i, σ, τ⟩
  simp only [LinearMap.comp_apply, hγ i σ τ, hq, hδ i σ τ, map_sum, TensorProduct.map_tmul]

end Comparison

/-- **The finite open-boundary realization theorem.** A prescribed coefficient
space can carry every original boundary entry and split each physical word
at the intermediate index if and only if the joint square through one more
than its dimension has rank no greater than that dimension.

The necessity direction even permits a splitting map with no axioms away
from the marked words. On the minimal image the map is coassociative and
multiplicative by `IsStackCoproduct.coassoc` and `IsStackCoproduct.map_mul`. -/
theorem exists_realization_iff (M : MPOTensor d D) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    (∃ (u : ∀ i, Site d i → V) (γ : V →ₗ[ℂ] V ⊗[ℂ] V),
      ReadsBoundaries M u ∧ IsStackCoproduct u γ) ↔
    rank M (finrank ℂ V + 1) (finrank ℂ V + 1) ≤ finrank ℂ V := by
  constructor
  · rintro ⟨u, γ, hu, hγ⟩
    exact hu.rank_le hγ _ _
  · intro hr
    obtain ⟨hfin, hle⟩ := (finite_imageSpace_iff M _).mpr hr
    let _ : FiniteDimensional ℂ (imageAlgebra M) := hfin
    have hdim : finrank ℂ (imageAlgebra M) ≤ finrank ℂ V := hle
    obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim
    obtain ⟨p, hp⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    have hpe (x : imageAlgebra M) : p (e x) = x :=
      LinearMap.congr_fun hp x
    obtain ⟨δ, hδ⟩ := (exists_stackCoproduct_iff _).mpr (mark_stackClosed M)
    refine ⟨fun i x ↦ e (mark M i x), TensorProduct.map e e ∘ₗ δ ∘ₗ p, ?_, ?_⟩
    · intro a b
      obtain ⟨f, hf⟩ := readsBoundaries_mark M a b
      refine ⟨f.comp p, fun i σ τ ↦ ?_⟩
      rw [LinearMap.comp_apply, hpe, hf]
    · intro i σ τ
      simp only [LinearMap.comp_apply, hpe, hδ i σ τ, map_sum, TensorProduct.map_tmul]

/-- When the marked vectors multiply by concatenation, the comparison also
intertwines the two algebra products. -/
theorem quotient_mul {V : Type} [NonUnitalRing V] [Module ℂ V]
    [SMulCommClass ℂ V V] [IsScalarTower ℂ V V] {u : ∀ i, Site d i → V}
    (hs : span ℂ (Set.range fun x : (i : ℕ) × Site d i ↦ u x.1 x.2) = ⊤)
    (hm : ∀ i j (σ τ : Fin (i + 1) → Fin d) (υ ω : Fin (j + 1) → Fin d),
      u i (σ, τ) * u j (υ, ω) = u (i + 1 + j)
        (Fin.append (m := i + 1) (n := j + 1) σ υ, Fin.append (m := i + 1) (n := j + 1) τ ω))
    {q : V →ₗ[ℂ] imageAlgebra M} (hq : ∀ i x, q (u i x) = mark M i x) :
    ∀ x y, q (x * y) = q x * q y := by
  apply (LinearMap.map_mul_iff q).mpr
  apply LinearMap.ext_on_range hs
  rintro ⟨i, σ, τ⟩
  apply LinearMap.ext_on_range hs
  rintro ⟨j, υ, ω⟩
  change q (u i (σ, τ) * u j (υ, ω)) = q (u i (σ, τ)) * q (u j (υ, ω))
  rw [hm, hq, hq, hq, mark_mul]

end MPOTensor.Rectangle
