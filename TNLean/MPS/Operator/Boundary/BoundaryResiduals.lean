/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleAction

/-!
# Arbitrary boundary labels and the two sides of a cut

For a family of amplitudes `p w e` the right boundary `e` is arbitrary.
The output vector retains all left marks. The span of right residuals is
the reachable and observable realization. Its word operators retain
exactly the information that can be seen in any left and right context.
This second characterization is what allows an MPO to act on a proper
subinterval without transforming either exterior.

For the classical one-output minimization theorem see Kiefer,
arXiv:2009.01217, Theorems 3.6, 3.7 and 4.3.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d : ℕ} {ι V Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

/-- A marked amplitude. Take the output to be a vector of left readings. -/
abbrev Language (d : ℕ) (ι V : Type) := List (Fin d) → ι → V

variable (p : Language d ι V)

/-- Residual after attaching a suffix and choosing a right input. -/
def residual (v : List (Fin d)) (e : ι) : List (Fin d) → V :=
  fun u ↦ p (u ++ v) e

/-- The space at a cut. Its dimension is the labelled Hankel rank. -/
def cutSpace : Submodule ℂ (List (Fin d) → V) :=
  span ℂ (Set.range fun z : List (Fin d) × ι ↦ residual p z.1 z.2)

/-- Attach a suffix to the right boundary, as a vector at the cut. -/
def cutVector (v : List (Fin d)) (e : ι) : cutSpace p :=
  ⟨residual p v e, subset_span ⟨(v, e), rfl⟩⟩

/-- Shift the cut by an arbitrary word, including the empty word. -/
def shift (w : List (Fin d)) : End ℂ (cutSpace p) :=
  (LinearMap.funLeft ℂ V (fun u ↦ u ++ w)).restrict (p := cutSpace p) (q := cutSpace p) <| by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨⟨v, e⟩, rfl⟩ := h
      convert (cutVector p (w ++ v) e).property using 1
      ext u
      simp [LinearMap.funLeft, cutVector, residual]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact (cutSpace p).smul_mem c ha

@[simp]
theorem shift_apply (w : List (Fin d)) (z : cutSpace p) (u : List (Fin d)) :
    (shift p w z).val u = z.val (u ++ w) := rfl

@[simp]
theorem shift_nil : shift p [] = 1 := by
  ext z u
  simp

theorem shift_append (u v : List (Fin d)) :
    shift p (u ++ v) = shift p u * shift p v := by
  ext z w
  simp

/-- Reading at the empty prefix gives the marked amplitude. -/
theorem shift_cutVector (u w v : List (Fin d)) (e : ι) :
    (shift p w (cutVector p v e)).val u = p (u ++ w ++ v) e := rfl

variable (A : List (Fin d) → End ℂ Y) (P : Y →ₗ[ℂ] V) (E : ι → Y)

/-- All left contexts act on a candidate bond vector. -/
def response : Y →ₗ[ℂ] List (Fin d) → V :=
  LinearMap.pi fun u ↦ P ∘ₗ A u

/-- The reachable bond maps onto the cut space, with kernel exactly
the vectors invisible after every prefix. No splitting of the boundary
maps is assumed. -/
theorem map_response_eq_cutSpace
    (hA : ∀ u v, A (u ++ v) = A u * A v)
    (hp : ∀ w e, P (A w (E e)) = p w e) :
    (span ℂ (Set.range fun z : List (Fin d) × ι ↦ A z.1 (E z.2))).map (response A P) =
      cutSpace p := by
  rw [Submodule.map_span, ← Set.range_comp, cutSpace]
  congr 2
  funext z u
  change P (A u (A z.1 (E z.2))) = p (u ++ z.1) z.2
  rw [← hp, hA]
  rfl

/-- In a reachable and observable realization the boundary language fixes
the bond and every word action, including the location of the cut. -/
theorem exists_equiv_cutSpace
    (hA : ∀ u v, A (u ++ v) = A u * A v)
    (hp : ∀ w e, P (A w (E e)) = p w e)
    (hr : span ℂ (Set.range fun z : List (Fin d) × ι ↦ A z.1 (E z.2)) = ⊤)
    (ho : Function.Injective (response A P)) :
    ∃ q : Y ≃ₗ[ℂ] cutSpace p, (∀ z u, (q z).val u = P (A u z)) ∧
      (∀ w z, q (A w z) = shift p w (q z)) ∧
      ∀ w e, q (A w (E e)) = cutVector p w e := by
  have heq := map_response_eq_cutSpace p A P E hA hp
  rw [hr, Submodule.map_top] at heq
  let q := (LinearEquiv.ofInjective _ ho).trans (LinearEquiv.ofEq _ _ heq)
  have hq (z : Y) (u) : (q z).val u = P (A u z) := rfl
  refine ⟨q, hq, ?_, ?_⟩
  · intro w z
    ext u
    rw [shift_apply, hq, hq, hA]
    rfl
  · intro w e
    ext u
    change P (A u (A w (E e))) = p (u ++ w) e
    rw [← hp, hA]
    rfl

/-- Word coefficients tested against all unchanged exteriors. -/
def ReadsContexts (y : StateWords d Y) : Prop :=
  ∀ (u v : List (Fin d)) (e : ι), ∃ L : Y →ₗ[ℂ] V,
    ∀ i σ, L (y i σ) = p (u ++ List.ofFn σ ++ v) e

/-- The operator at the cut for a positive physical word. -/
def cutWords : StateWords d (End ℂ (cutSpace p)) :=
  fun _ σ ↦ shift p (List.ofFn σ)

private theorem cutVector_span :
    span ℂ (Set.range fun z : List (Fin d) × ι ↦ cutVector p z.1 z.2) = ⊤ := by
  apply Submodule.map_injective_of_injective (cutSpace p).injective_subtype
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
  rfl

private def inspectCut (t : List (Fin d) × List (Fin d) × ι) :
    End ℂ (cutSpace p) →ₗ[ℂ] V where
  toFun T := (T (cutVector p t.2.1 t.2.2)).val t.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Retaining every pair of exterior words is equivalent to retaining
the full operator of the interior on the reduced bond. -/
theorem readsContexts_iff (y : StateWords d Y) :
    ReadsContexts p y ↔
      ∃ L : Y →ₗ[ℂ] End ℂ (cutSpace p), ∀ i σ, L (y i σ) = cutWords p i σ := by
  have hi : ∀ T, (∀ t, inspectCut p t T = 0) → T = 0 := by
    intro T hT
    apply LinearMap.ext_on_range (cutVector_span p)
    rintro ⟨v, e⟩
    exact Subtype.ext (funext fun u ↦ hT (u, v, e))
  simpa only [ReadsContexts, Prod.forall, Sigma.forall] using!
    (exists_map_iff_readouts
      (fun z : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ y z.1 z.2)
      (fun z ↦ cutWords p z.1 z.2) hi).symm

/-- The least dimension compatible with arbitrary exterior words and
repeated action on the interior is attained on the paired cut operators. -/
theorem exists_cutAction {B : Type} [AddCommGroup B] [Module ℂ B]
    {b : ∀ i, Site d i → B} {δ : B →ₗ[ℂ] B ⊗[ℂ] B} (hδ : IsStackCoproduct b δ) :
    ReadsContexts p (actionMark b (cutWords p)) ∧
    ∃ α, IsWordAction b (actionMark b (cutWords p)) α := by
  obtain ⟨q, α, hq, ha⟩ := hδ.exists_minimal_action (cutWords p)
  exact ⟨(readsContexts_iff _ _).mpr ⟨q, hq⟩, α, ha⟩

/-- Every competing linear model for actions in unchanged exteriors
has at least the dimension of the paired cut operators. -/
theorem ReadsContexts.finrank_le {p : Language d ι V}
    {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ Y]
    {b : ∀ i, Site d i → B} {α : Y →ₗ[ℂ] B ⊗[ℂ] Y}
    {y : StateWords d Y} (hy : ReadsContexts p y) (ha : IsWordAction b y α) :
    finrank ℂ (actionSpace b (cutWords p)) ≤ finrank ℂ Y := by
  obtain ⟨q, hq⟩ := (readsContexts_iff _ _).mp hy
  exact ha.finrank_le q hq

section Product

variable {D : ℕ} (M : MPOTensor d D) {Z : Type}
  [NonUnitalRing Z] [Module ℂ Z] [SMulCommClass ℂ Z Z] [IsScalarTower ℂ Z Z]

/-- The state coefficients represent concatenation of positive words. -/
def JoinsWords (x : StateWords d Z) : Prop :=
  ∀ (i j : ℕ) (σ : Fin (i + 1) → Fin d) (τ : Fin (j + 1) → Fin d),
    x i σ * x j τ = x (i + 1 + j) (Fin.append (m := i + 1) (n := j + 1) σ τ)

/-- Acting with all operator endpoints open respects the two sides of a cut. -/
theorem JoinsWords.acted {x : StateWords d Z} (hx : JoinsWords x) :
    JoinsWords (Rectangle.acted (mark M) x) := by
  intro i j σ τ
  symm
  exact contract_append _ _ _ _ _ _ (fun μ ν ↦ mark_mul M i j σ μ τ ν) (hx i j)

/-- The paired state coefficients multiply componentwise. -/
theorem JoinsWords.paired {x : StateWords d Z} (hx : JoinsWords x) :
    JoinsWords (fun i σ ↦ (x i σ, Rectangle.acted (mark M) x i σ)) :=
  fun i j σ τ ↦ Prod.ext (hx i j σ τ) (hx.acted M i j σ τ)

/-- A coaction on spanning word coefficients respects the product
whenever the coefficients represent concatenation. -/
theorem IsWordAction.map_mul {x : StateWords d Z}
    {α : Z →ₗ[ℂ] imageAlgebra M ⊗[ℂ] Z} (ha : IsWordAction (mark M) x α)
    (hx : JoinsWords x)
    (hs : span ℂ (Set.range fun t : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ x t.1 t.2) = ⊤) :
    ∀ a b, α (a * b) = α a * α b := by
  apply (LinearMap.map_mul_iff α).mpr
  apply LinearMap.ext_on_range hs
  rintro ⟨i, σ⟩
  apply LinearMap.ext_on_range hs
  rintro ⟨j, τ⟩
  change α (x i σ * x j τ) = α (x i σ) * α (x j τ)
  rw [hx, ha, ha, ha, hx.acted M i j σ τ]

theorem joinsWords_cutWords : JoinsWords (cutWords p) := by
  intro i j σ τ
  simp only [cutWords, List.ofFn_fin_append, shift_append]

/-- Positive segment coefficients with all exterior and stack readings.
Their componentwise product joins adjacent segments. -/
def cutAlgebra :
    NonUnitalSubalgebra ℂ
      (End ℂ (cutSpace p) × (imageAlgebra M ⊗[ℂ] End ℂ (cutSpace p))) where
  toSubmodule := actionSpace (mark M) (cutWords p)
  mul_mem' := by
    intro a b ha hb
    apply mul_mem_span _ _ ha hb
    rintro _ ⟨⟨i, σ⟩, rfl⟩ _ ⟨⟨j, τ⟩, rfl⟩
    exact ⟨⟨i + 1 + j, Fin.append (m := i + 1) (n := j + 1) σ τ⟩,
      ((joinsWords_cutWords p).paired M i j σ τ).symm⟩

/-- A marked interval with the operator and exterior readings retained. -/
def segment : StateWords d (cutAlgebra p M) :=
  actionMark (mark M) (cutWords p)

/-- Segment labels test all equalities of linear maps out of the cut algebra. -/
theorem segment_span :
    span ℂ (Set.range fun t : (i : ℕ) × (Fin (i + 1) → Fin d) ↦
      segment p M t.1 t.2) = ⊤ :=
  actionMark_span _ _

theorem joinsWords_segment : JoinsWords (segment p M) :=
  fun i j σ τ ↦ Subtype.ext ((joinsWords_cutWords p).paired M i j σ τ)

/-- With a fixed MPO, the minimal segment model admits a multiplicative
action. Coassociativity follows on the spanning segment labels.
Both cuts and arbitrary exteriors are retained. -/
theorem exists_segmentAction :
    ReadsContexts p (segment p M) ∧
    ∃ α : cutAlgebra p M →ₗ[ℂ] imageAlgebra M ⊗[ℂ] cutAlgebra p M,
      IsWordAction (mark M) (segment p M) α ∧ ∀ a b, α (a * b) = α a * α b := by
  obtain ⟨δ, hδ, _⟩ := existsUnique_stackCoproduct M
  obtain ⟨hc, α, hα⟩ := exists_cutAction p hδ
  refine ⟨hc, α, hα, ?_⟩
  exact IsWordAction.map_mul M (x := segment p M) hα (joinsWords_segment p M)
    (segment_span p M)

/-- Any spanning realization that allows both exterior readings and another
operator layer factors uniquely onto the segment model. -/
theorem ReadsContexts.existsUnique_quotient {p : Language d ι V}
    {y : StateWords d Y} {α : Y →ₗ[ℂ] imageAlgebra M ⊗[ℂ] Y}
    (hy : ReadsContexts p y) (ha : IsWordAction (mark M) y α)
    (hs : span ℂ (Set.range fun t : (i : ℕ) × (Fin (i + 1) → Fin d) ↦ y t.1 t.2) = ⊤) :
    ∃! q : Y →ₗ[ℂ] cutAlgebra p M,
      Function.Surjective q ∧ ∀ i σ, q (y i σ) = segment p M i σ := by
  obtain ⟨L, hL⟩ := (readsContexts_iff p y).mp hy
  obtain ⟨q, hq, hw⟩ := ha.exists_quotient L hL
  refine ⟨q, ⟨hq, hw⟩, ?_⟩
  rintro q' ⟨_, hw'⟩
  exact LinearMap.ext_on_range hs fun ⟨i, σ⟩ ↦ (hw' i σ).trans (hw i σ).symm

end Product


end MPOTensor.Rectangle
