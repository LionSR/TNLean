/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.RectangleIntervention
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Testing the observable algebra of every interval

Compare the open readings of a tensor with a reference whose one-site coefficients span
a unital algebra. Once the one- and two-site readings belong to the reference spaces,
adding a site acts on coefficients by a single linear map. Its powers can lose directions,
even when the first two tests give equality.

* `IsSiteProduct.exists_extension` derives the map from those two tests.
* `IsSiteProduct.range_eq_all_iff` tests equality of the linear spaces.
* `IsStackCoproduct.readoutAlgebra_eq_all_iff` tests equality after products of readings.

The last test permits a tensor with no finite-dimensional realization of all open stacks.
A single layer of that tensor has a finite bond space. Only the reference needs a fixed
rule for stacking. All intervals here have positive length, with index zero denoting one site.
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped TensorProduct

namespace MPOTensor.Rectangle

variable {d D : ℕ}

/-- Prefixing one site multiplies its coefficient on the left. -/
def IsSiteProduct {A : Type} [Mul A] (u : ∀ i, Site d i → A) : Prop :=
  ∀ (i : ℕ) (a : Site d 0) (x : Site d i),
    u (i + 1) (Fin.cons (a.1 0) x.1, Fin.cons (a.2 0) x.2) = u 0 a * u i x

/-- One open layer is a product on the original bond space. -/
theorem isSiteProduct_evalWord (M : MPOTensor d D) :
    IsSiteProduct (d := d) fun _ x ↦ evalWord M (List.ofFn x.1) (List.ofFn x.2) := by
  intro i a x
  simp only [List.ofFn_succ, List.ofFn_zero, evalWord_cons, evalWord_nil, Matrix.mul_one,
    Fin.cons_zero, Fin.cons_succ]

/-- The same product rule holds for the common coefficients of all open stacks. -/
theorem isSiteProduct_mark (M : MPOTensor d D) : IsSiteProduct (mark M) := by
  intro i a x
  apply Subtype.ext
  funext j
  exact isSiteProduct_evalWord (stackedTensor M (j + 1)) i a x

section Products

variable {E B : Type} [Ring E] [Algebra ℂ E]
  [NonUnitalRing B] [Module ℂ B] [SMulCommClass ℂ B B] [IsScalarTower ℂ B B]
  {u : ∀ i, Site d i → E} {v : ∀ i, Site d i → B}

/-- If one site spans the reference algebra, boundary readings are faithful on every
positive interval. A linear combination of one-site coefficients inserts the identity. -/
theorem IsSiteProduct.readout_injective (hu : IsSiteProduct u)
    (hs : span ℂ (Set.range (u 0)) = ⊤) (i : ℕ) : Function.Injective (readout u i) := by
  intro f g h
  induction i with
  | zero =>
    exact LinearMap.ext_on_range hs fun x ↦ congrArg (fun A ↦ A x.1 x.2) h
  | succ i ih =>
    apply ih
    ext σ τ
    have he : f ∘ₗ LinearMap.mulRight ℂ (u i (σ, τ)) =
        g ∘ₗ LinearMap.mulRight ℂ (u i (σ, τ)) := by
      apply LinearMap.ext_on_range hs
      intro a
      change f (u 0 a * u i (σ, τ)) = g (u 0 a * u i (σ, τ))
      rw [← hu]
      exact congrArg (fun A ↦ A (Fin.cons (a.1 0) σ) (Fin.cons (a.2 0) τ)) h
    simpa [readout] using LinearMap.congr_fun he 1

omit [SMulCommClass ℂ B B] [IsScalarTower ℂ B B] in
private theorem range_subset_iff (i : ℕ) :
    Set.range (readout v i) ⊆ Set.range (readout u i) ↔
      ∃ L : E →ₗ[ℂ] B, ∀ x, L (u i x) = v i x := by
  have sep : ∀ x : B, (∀ f : Dual ℂ B, f x = 0) → x = 0 :=
    fun x ↦ (Module.forall_dual_apply_eq_zero_iff ℂ x).mp
  rw [exists_map_iff_readouts _ _ (f := id) sep]
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (Set.mem_range_self f)
    exact ⟨g, fun x ↦ congrArg (fun A ↦ A x.1 x.2) hg⟩
  · rintro h _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := h f
    exact ⟨g, Matrix.ext fun σ τ ↦ hg (σ, τ)⟩

private theorem mul_eq_of_two_sites (hu : IsSiteProduct u) (hv : IsSiteProduct v)
    (hs : span ℂ (Set.range (u 0)) = ⊤)
    {L Q : E →ₗ[ℂ] B} (hL : ∀ x, L (u 0 x) = v 0 x) (hQ : ∀ x, Q (u 1 x) = v 1 x)
    (x y : E) : L x * L y = Q (x * y) := by
  refine LinearMap.congr_fun (LinearMap.ext_on_range
    (f := LinearMap.mulRight ℂ (L y) ∘ₗ L) (g := Q ∘ₗ LinearMap.mulRight ℂ y) hs ?_) x
  intro a
  refine LinearMap.congr_fun (LinearMap.ext_on_range
    (f := LinearMap.mulLeft ℂ (L (u 0 a)) ∘ₗ L)
    (g := Q ∘ₗ LinearMap.mulLeft ℂ (u 0 a)) hs ?_) y
  intro b
  change L (u 0 a) * L (u 0 b) = Q (u 0 a * u 0 b)
  rw [hL, hL, ← hu, hQ, hv]

/-- Inclusion of the one- and two-site readings determines all longer coefficients.
For a one-site map `L`, each additional site contributes right multiplication by `L 1`. -/
theorem IsSiteProduct.exists_extension (hu : IsSiteProduct u) (hv : IsSiteProduct v)
    (hs : span ℂ (Set.range (u 0)) = ⊤)
    (h₁ : Set.range (readout v 0) ⊆ Set.range (readout u 0))
    (h₂ : Set.range (readout v 1) ⊆ Set.range (readout u 1)) :
    ∃ L : E →ₗ[ℂ] B, ∀ i x, v i x = (LinearMap.mulRight ℂ (L 1) ^ i) (L (u i x)) := by
  obtain ⟨L, hL⟩ := (range_subset_iff 0).mp h₁
  obtain ⟨Q, hQ⟩ := (range_subset_iff 1).mp h₂
  have mul := mul_eq_of_two_sites hu hv hs hL hQ
  let F : End ℂ B := LinearMap.mulRight ℂ (L 1)
  have step (x y : E) : L x * L y = F (L (x * y)) := by
    change L x * L y = L (x * y) * L 1
    rw [mul, mul, mul_one]
  have right (x y : B) (i : ℕ) : x * (F ^ i) y = (F ^ i) (x * y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change x * ((F ^ i) y * L 1) = (F ^ i) (x * y) * L 1
      rw [← mul_assoc, ih]
  refine ⟨L, ?_⟩
  intro i
  induction i with
  | zero => exact fun x ↦ (hL x).symm
  | succ i ih =>
    rintro ⟨σ, τ⟩
    let a : Site d 0 := (fun _ ↦ σ 0, fun _ ↦ τ 0)
    let x : Site d i := (Fin.tail σ, Fin.tail τ)
    have peel {A : Type} [Mul A] {w : ∀ j, Site d j → A} (hw : IsSiteProduct w) :
        w (i + 1) (σ, τ) = w 0 a * w i x := by
      simpa only [a, x, Fin.cons_self_tail] using hw i a x
    change v (i + 1) (σ, τ) = (F ^ (i + 1)) (L _)
    rw [peel hv, peel hu, ih, ← hL, right, step, pow_succ, mul_apply_eq_comp]

variable [FiniteDimensional ℂ B]

/-- At every length the readings are reference readings. Every reference label
attained on `dim B + 1` sites is attained at all lengths, with possibly different
physical boundary coordinates. -/
theorem IsSiteProduct.readout_stable (hu : IsSiteProduct u) (hv : IsSiteProduct v)
    (hs : span ℂ (Set.range (u 0)) = ⊤)
    (h₁ : Set.range (readout v 0) ⊆ Set.range (readout u 0))
    (h₂ : Set.range (readout v 1) ⊆ Set.range (readout u 1)) (i : ℕ) :
    Set.range (readout v i) ⊆ Set.range (readout u i) ∧
    ∀ f, readout u (finrank ℂ B) f ∈ Set.range (readout v (finrank ℂ B)) →
      readout u i f ∈ Set.range (readout v i) := by
  obtain ⟨L, hL⟩ := hu.exists_extension hv hs h₁ h₂
  let F : End ℂ B := LinearMap.mulRight ℂ (L 1)
  let P (j : ℕ) := (F ^ j) ∘ₗ L
  have hP (j : ℕ) (g : Dual ℂ B) : readout u j ((P j).dualMap g) = readout v j g := by
    ext σ τ
    change g ((F ^ j) (L (u j (σ, τ)))) = g (v j (σ, τ))
    rw [hL]
  constructor
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, hP i g⟩
  · rintro f ⟨g, hg⟩
    let r := finrank ℂ B
    have hm : f ∈ LinearMap.range (P r).dualMap :=
      ⟨g, hu.readout_injective hs r ((hP r g).trans hg)⟩
    have le : LinearMap.range (P r).dualMap ≤ LinearMap.range (P i).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
        LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      apply dualAnnihilator_anti
      exact fun x hx ↦ End.ker_pow_le_ker_pow_finrank F i (show L x ∈ _ from hx)
    obtain ⟨h, rfl⟩ := le hm
    exact ⟨h, (hP i h).symm⟩

/-- A finite test for equality of the linear boundary spaces at all positive lengths.
Inclusion need only be checked at lengths one and two, and the reverse inclusion
at a single length fixed by the dimension of the tested coefficient algebra. -/
theorem IsSiteProduct.range_eq_all_iff (hu : IsSiteProduct u) (hv : IsSiteProduct v)
    (hs : span ℂ (Set.range (u 0)) = ⊤) :
    (∀ i, Set.range (readout v i) = Set.range (readout u i)) ↔
      Set.range (readout v 0) ⊆ Set.range (readout u 0) ∧
      Set.range (readout v 1) ⊆ Set.range (readout u 1) ∧
      Set.range (readout u (finrank ℂ B)) ⊆ Set.range (readout v (finrank ℂ B)) := by
  refine ⟨fun h ↦ ⟨(h 0).le, (h 1).le, (h _).ge⟩, ?_⟩
  rintro ⟨h₁, h₂, hlast⟩ i
  obtain ⟨le, back⟩ := hu.readout_stable hv hs h₁ h₂ i
  refine Set.Subset.antisymm le ?_
  rintro _ ⟨f, rfl⟩
  exact back f (hlast (Set.mem_range_self f))

end Products

/-- Linear combinations of products of one or more boundary readings.
The ambient identity need not act on the physical support. -/
def readoutAlgebra {B : Type} [AddCommGroup B] [Module ℂ B]
    (v : ∀ i, Site d i → B) (i : ℕ) :=
  NonUnitalAlgebra.adjoin ℂ (Set.range (readout v i))

section Stacks

variable {E B : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
  {u : ∀ i, Site d i → E} {v : ∀ i, Site d i → B} {δ : E →ₗ[ℂ] E ⊗[ℂ] E}

/-- A prescription for transporting single-layer readings also transports products,
because the reference uses the same multiplication of boundary labels at both lengths. -/
private theorem IsStackCoproduct.transfer (hδ : IsStackCoproduct u δ) {i j : ℕ}
    (hs : Set.range (readout v i) ⊆ Set.range (readout u i))
    (ht : ∀ f, readout u i f ∈ Set.range (readout v i) →
      readout u j f ∈ Set.range (readout v j)) {A} (hA : A ∈ readoutAlgebra v i) :
    ∃ f, readout u i f = A ∧ readout u j f ∈ readoutAlgebra v j := by
  induction hA using NonUnitalAlgebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨f, rfl⟩ := hs hX
    exact ⟨f, rfl, NonUnitalAlgebra.subset_adjoin ℂ (ht f hX)⟩
  | zero => exact ⟨0, rfl, (readoutAlgebra v j).zero_mem⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨f, rfl, hf⟩ := ha
    obtain ⟨g, rfl, hg⟩ := hb
    exact ⟨f + g, rfl, (readoutAlgebra v j).add_mem hf hg⟩
  | smul c _ _ ha =>
    obtain ⟨f, rfl, hf⟩ := ha
    exact ⟨c • f, rfl, (readoutAlgebra v j).smul_mem c hf⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨f, rfl, hf⟩ := ha
    obtain ⟨g, rfl, hg⟩ := hb
    exact ⟨stack δ f g, hδ.readout_stack i f g, by
      rw [hδ.readout_stack]
      exact (readoutAlgebra v j).mul_mem hf hg⟩

/-- After identifying the generated algebra, the physical commutator with just
one layer tests whether an insertion can be read from the fused reference label. -/
theorem IsStackCoproduct.inserted_mem_range_iff_of_readoutAlgebra
    (hδ : IsStackCoproduct u δ) {ε : Dual ℂ E} (hε : IsStackUnit δ ε) (i : ℕ)
    (he : (readoutAlgebra v i : Set _) = Set.range (readout u i))
    (X : Matrix (Fin (i + 1) → Fin d) (Fin (i + 1) → Fin d) ℂ) :
    (∀ σ τ, inserted u i X σ τ ∈ LinearMap.range δ) ↔
      ∀ g : Dual ℂ B, Commute (readout u i ε * X * readout u i ε) (readout v i g) := by
  rw [hδ.inserted_mem_range_iff hε]
  constructor
  · intro h g
    have hm : readout v i g ∈ (readoutAlgebra v i : Set _) :=
      NonUnitalAlgebra.subset_adjoin ℂ (Set.mem_range_self g)
    rw [he] at hm
    obtain ⟨f, hf⟩ := hm
    rw [← hf]
    exact h f
  · intro h f
    have hm : readout u i f ∈ (readoutAlgebra v i : Set _) := he.ge (Set.mem_range_self f)
    apply NonUnitalAlgebra.commute_of_mem_adjoin_of_forall_mem_commute hm
    rintro _ ⟨g, rfl⟩
    exact h g

end Stacks

variable {E B : Type} [Ring E] [Algebra ℂ E]
  [NonUnitalRing B] [Module ℂ B] [SMulCommClass ℂ B B] [IsScalarTower ℂ B B]
  [FiniteDimensional ℂ B] {u : ∀ i, Site d i → E} {v : ∀ i, Site d i → B}
  {δ : E →ₗ[ℂ] E ⊗[ℂ] E}

/-- A finite test for the entire interval algebra. The first two tests use only
one layer. At the final test one may form arbitrary products, but only at one
length. Neither vertical closure nor a unit in the tested algebra is assumed. -/
theorem IsStackCoproduct.readoutAlgebra_eq_all_iff (hδ : IsStackCoproduct u δ)
    (hu : IsSiteProduct u) (hv : IsSiteProduct v) (hs : span ℂ (Set.range (u 0)) = ⊤) :
    (∀ i, (readoutAlgebra v i : Set _) = Set.range (readout u i)) ↔
      Set.range (readout v 0) ⊆ Set.range (readout u 0) ∧
      Set.range (readout v 1) ⊆ Set.range (readout u 1) ∧
      Set.range (readout u (finrank ℂ B)) ⊆ readoutAlgebra v (finrank ℂ B) := by
  constructor
  · intro h
    refine ⟨?_, ?_, (h _).ge⟩
    · rw [← h]
      exact NonUnitalAlgebra.subset_adjoin ℂ
    · rw [← h]
      exact NonUnitalAlgebra.subset_adjoin ℂ
  · rintro ⟨h₁, h₂, hlast⟩ i
    obtain ⟨le, back⟩ := hu.readout_stable hv hs h₁ h₂ i
    refine Set.Subset.antisymm ?_ ?_
    · intro A hA
      obtain ⟨f, hf, _⟩ := hδ.transfer (j := i) le (fun _ h ↦ h) hA
      exact ⟨f, hf⟩
    · rintro _ ⟨f, rfl⟩
      have hr := (hu.readout_stable hv hs h₁ h₂ (finrank ℂ B)).1
      obtain ⟨g, hg, hmem⟩ := hδ.transfer hr back (hlast (Set.mem_range_self f))
      rwa [← hu.readout_injective hs _ hg]

/-- For a table whose rectangular rank has stabilized at `r`, the linear test
uses the full stack readings on intervals of lengths one, two and `r + 1`. -/
theorem range_mark_eq_all_iff (M : MPOTensor d D) {n m : ℕ}
    (hr : rank M n m = rank M (n + 1) (m + 1))
    (hu : IsSiteProduct u) (hs : span ℂ (Set.range (u 0)) = ⊤) :
    (∀ i, Set.range (readout (mark M) i) = Set.range (readout u i)) ↔
      Set.range (readout (mark M) 0) ⊆ Set.range (readout u 0) ∧
      Set.range (readout (mark M) 1) ⊆ Set.range (readout u 1) ∧
      Set.range (readout u (rank M n m)) ⊆ Set.range (readout (mark M) (rank M n m)) := by
  obtain ⟨hfin, he⟩ := finite_and_finrank_imageSpace (M := M) hr
  let _ : FiniteDimensional ℂ (imageAlgebra M) := hfin
  have he' : finrank ℂ (imageAlgebra M) = rank M n m := he
  rw [← he']
  exact hu.range_eq_all_iff (isSiteProduct_mark M) hs

end MPOTensor.Rectangle
