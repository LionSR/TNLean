/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Isometry.UnitPhaseScalar
public import QICLean.Circuit.Compile.PermGate
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.UnitaryRegion
public import QICLean.ManyBody.Sites.PairSwap

/-!
# Lifting a circuit on a ring to two copies of the ring

The tools for the lower bound of `TNLean.MPS.Examples.Shift.RingShiftCircuit`
(arXiv:2103.13367, `main.tex`, lines 226–234): conjugation by products of local unitaries, one
layer of swaps as a circuit, the left shift `QuantumCircuit.ringShift` of a ring of qudits, and
the lift of a unitary circuit on the ring of `N` sites to an open chain of `2N` sites made of two
copies of the ring.

* `QuantumCircuit.RingShift.circuit_step`: conjugation by the lift of a circuit grows the
  operators supported on the left part of the chain by at most its depth, and agrees with the
  circuit away from the cut.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

/-! ### Conjugation by products of local unitaries -/

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)]

/-- Conjugation by a product is conjugation by its factors, the right factor outermost.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_mul_mul_mul {ι : Type*} [Fintype ι] (A B Y : Matrix ι ι ℂ) :
    (A * B)ᴴ * Y * (A * B) = Bᴴ * (Aᴴ * Y * A) * B := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by a unitary commuting with `Y` fixes `Y`.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_mul_mul_of_commute {W Y : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) (h : Commute W Y) : Wᴴ * Y * W = Y := by
  rw [Matrix.mul_assoc, ← h.eq, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp hW, Matrix.one_mul]

/-- **The light cone of a product of local unitaries.** Let `W₁ ⋯ Wₙ` be unitaries on pairwise
disjoint regions `D₁, …, Dₙ`. Conjugation by their product maps an operator on `R` to an operator
on every region `T ⊇ R` that contains each `Dᵢ` meeting `R`.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_list_prod_mul_mul_mem_supportedOperators :
    ∀ (F : List (Finset S × Matrix (Config X) (Config X) ℂ)),
      (∀ g ∈ F, g.2 ∈ supportedOperators X g.1 ∧ g.2 ∈ unitaryGroup _ ℂ) →
      F.Pairwise (fun g h ↦ Disjoint g.1 h.1) → ∀ {R T : Finset S}, R ⊆ T →
      (∀ g ∈ F, ¬Disjoint g.1 R → g.1 ⊆ T) → ∀ {Y : Matrix (Config X) (Config X) ℂ},
      Y ∈ supportedOperators X R →
      ((F.map Prod.snd).prod)ᴴ * Y * (F.map Prod.snd).prod ∈ supportedOperators X T
  | [], _, _, _, _, hRT, _, Y, hY => by
    simpa using supportedOperators_mono hRT hY
  | g :: F, hF, hp, R, T, hRT, hT, Y, hY => by
    have hg := hF g List.mem_cons_self
    rw [List.map_cons, List.prod_cons, conjTranspose_mul_mul_mul]
    have hF' := fun h hh ↦ hF h (List.mem_cons_of_mem g hh)
    by_cases hd : Disjoint g.1 R
    · rw [conjTranspose_mul_mul_of_commute hg.2
        (commute_of_mem_supportedOperators_of_disjoint hg.1 hY hd)]
      exact conjTranspose_list_prod_mul_mul_mem_supportedOperators F hF' hp.of_cons hRT
        (fun h hh ↦ hT h (List.mem_cons_of_mem g hh)) hY
    · refine conjTranspose_list_prod_mul_mul_mem_supportedOperators F hF' hp.of_cons
        (Finset.union_subset hRT (hT g List.mem_cons_self hd)) (fun h hh hhR ↦ ?_)
        (mul_mem (mul_mem (star_mem (supportedOperators_mono Finset.subset_union_right hg.1))
          (supportedOperators_mono Finset.subset_union_left hY))
          (supportedOperators_mono Finset.subset_union_right hg.1))
      refine hT h (List.mem_cons_of_mem g hh) fun hhR' ↦ hhR ?_
      exact Finset.disjoint_union_right.mpr ⟨hhR', (List.rel_of_pairwise_cons hp hh).symm⟩

/-- Conjugation by a unitary is multiplicative.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_mul_mul_mul_conj {W : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) (A B : Matrix (Config X) (Config X) ℂ) :
    Wᴴ * (A * B) * W = (Wᴴ * A * W) * (Wᴴ * B * W) := by
  have h : W * Wᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hW
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W, h, Matrix.one_mul]

/-- **Conjugation on the operators on a region is fixed by single sites.** If conjugation by a
unitary `W` maps the operators on each site of `A` to operators on `B`, it maps the operators
on `A` to operators on `B`.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_mul_mul_mem_of_forall_site {W : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) {A B : Finset S}
    (h : ∀ v ∈ A, ∀ M : Matrix (X v) (X v) ℂ,
      Wᴴ * piKronecker (Function.update (fun w ↦ (1 : Matrix (X w) (X w) ℂ)) v M) * W ∈
        supportedOperators X B)
    {Y : Matrix (Config X) (Config X) ℂ} (hY : Y ∈ supportedOperators X A) :
    Wᴴ * Y * W ∈ supportedOperators X B := by
  have hprod : ∀ D ⊆ A, ∀ m : (v : S) → Matrix (X v) (X v) ℂ, (∀ v ∉ D, m v = 1) →
      Wᴴ * piKronecker m * W ∈ supportedOperators X B := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ m hm
      have : m = fun w ↦ 1 := funext fun v ↦ hm v (Finset.notMem_empty v)
      rw [this, piKronecker_one, Matrix.mul_one, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff'.mp hW]
      exact one_mem _
    | insert v D hv ih =>
      intro hDA m hm
      have hsplit : piKronecker m = piKronecker (Function.update m v 1) *
          piKronecker (Function.update (fun w ↦ (1 : Matrix (X w) (X w) ℂ)) v (m v)) := by
        rw [piKronecker_mul]
        congr 1
        funext w
        by_cases hw : w = v
        · subst hw; simp
        · simp [Function.update_of_ne hw]
      rw [hsplit, conjTranspose_mul_mul_mul_conj hW]
      refine mul_mem (ih ((Finset.subset_insert v D).trans hDA) _ fun w hw ↦ ?_)
        (h v (hDA (Finset.mem_insert_self v D)) _)
      by_cases hwv : w = v
      · subst hwv; simp
      · rw [Function.update_of_ne hwv]
        exact hm w fun h' ↦ (Finset.mem_insert.mp h').elim hwv hw
  induction hY using supportedOperators_induction with
  | prod m hm => exact hprod A le_rfl m hm
  | add A' B' _ _ ihA ihB => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ihA ihB
  | smul μ A' _ ih => rw [Matrix.mul_smul, Matrix.smul_mul]; exact SMulMemClass.smul_mem μ ih

/-- **No unitary conjugation shrinks the support.** Conjugation by a unitary cannot map the
operators on `A` into the operators on `A` supported also on `B`, when a site of `A` with at
least two states lies outside `B`.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem false_of_conjTranspose_mul_mul_mem {W : Matrix (Config X) (Config X) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) {A B : Finset S} {v : S} (hvA : v ∈ A) (hvB : v ∉ B)
    [∀ w, Nonempty (X w)] [Nontrivial (X v)]
    (h : ∀ Y ∈ supportedOperators X A,
      Wᴴ * Y * W ∈ supportedOperators X A ∧ Wᴴ * Y * W ∈ supportedOperators X B) : False := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (X v)
  let f : supportedOperators X A →ₗ[ℂ] supportedOperators X A :=
    { toFun := fun Y ↦ ⟨Wᴴ * Y * W, (h Y Y.prop).1⟩
      map_add' := fun Y Y' ↦ Subtype.ext (by simp [Matrix.add_mul, Matrix.mul_add])
      map_smul' := fun μ Y ↦ Subtype.ext (by simp) }
  have : FiniteDimensional ℂ (supportedOperators X A) :=
    FiniteDimensional.of_injective (supportedOperators X A).toSubalgebra.val.toLinearMap
      Subtype.val_injective
  have hinj : Function.Injective f := fun Y Y' hYY' ↦ by
    have h' := congrArg (fun Z : supportedOperators X A ↦ W * (Z : Matrix _ _ ℂ) * Wᴴ) hYY'
    have hW₁ : W * Wᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hW
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_assoc, hW₁, Matrix.one_mul]
      at h'
    simp only [Matrix.mul_assoc, hW₁, Matrix.mul_one] at h'
    exact Subtype.ext h'
  let E : Matrix (Config X) (Config X) ℂ := diagonal fun σ ↦ if σ v = p then 1 else 0
  have hE : E ∈ supportedOperators X {v} := diagonal_mem_supportedOperators fun σ τ hστ ↦ by
    rw [hστ v (Finset.mem_singleton_self v)]
  obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective.mp hinj)
    ⟨E, supportedOperators_mono (Finset.singleton_subset_iff.mpr hvA) hE⟩
  have hEB : E ∈ supportedOperators X B := by
    have := (h Y Y.prop).2
    rwa [show Wᴴ * Y * W = E from congrArg Subtype.val hY] at this
  let σ₀ : Config X := fun w ↦ Classical.arbitrary _
  have key := (mem_supportedOperators_iff.mp hEB).2 (Function.update σ₀ v p)
    (Function.update σ₀ v p) (Function.update σ₀ v q) (Function.update σ₀ v q)
    (fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hvB),
      Function.update_of_ne (ne_of_mem_of_not_mem hw hvB)])
    (fun w hw ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hvB),
      Function.update_of_ne (ne_of_mem_of_not_mem hw hvB)]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp [E, hpq.symm] at key


/-! ### One layer of swaps -/

/-- **A permutation of the sites by one layer of swaps.** A permutation of the sites that maps
each cell of a family of disjoint cells to itself, and fixes every other site, is a unitary
circuit of depth one.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem isUnitaryCircuit_sitePermOp_of_cells {S : Type} [Fintype S] [DecidableEq S]
    {Γ : Geometry S} {α : Type} [Fintype α] [DecidableEq α]
    (C : Finset Γ.Cell) (hC : (C : Set Γ.Cell).PairwiseDisjoint Γ.cell) (π : Equiv.Perm S)
    (hπ : ∀ b ∈ C, ∀ v ∈ Γ.cell b, π v ∈ Γ.cell b) (hfix : ∀ v, v ∉ C.biUnion Γ.cell → π v = v) :
    IsUnitaryCircuit Γ 1 (sitePermOp (α := α) π) := by
  classical
  have hone : ∀ {β : Type} [Fintype β] [DecidableEq β],
      (KrausFamily.single (1 : Matrix β β ℂ)).IsUnitary :=
    KrausFamily.isUnitary_single (one_mem _)
  have hL : (Layer.ofCells (G := KrausGate) C hC fun b ↦
      permGate (α := α) π (Γ.cell b) (hπ b b.property)).Forall KrausGate.ev
        KrausFamily.IsUnitary :=
    Layer.forall_ofCells _ hone _ _ _ fun b ↦ isUnitary_permGate π _ (hπ b b.property)
  obtain ⟨i⟩ := (Layer.nonempty_unique_index_of_forall_isUnitary hL).map fun u ↦ u.default
  exact ⟨UnitaryCircuit.ofLayer _ hL, (UnitaryCircuit.depth_ofLayer _ hL).trans_le
    (Layer.depth_le_one _), (UnitaryCircuit.op_ofLayer _ hL i).trans
      (kraus_ofCells_permGate C hC π hπ hfix i)⟩

/-! ### The shift -/

/-- **The left shift on a ring of qudits.** The unitary `T` with
`T |n₁, n₂, …, n_N⟩ = |n₂, …, n_N, n₁⟩`, moving the content of each site `v` to the site `v - 1`.

Source: arXiv:2103.13367, `main.tex`, lines 226–234. -/
noncomputable def ringShift (N : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ :=
  sitePermOp (finRotate N).symm

end QuantumCircuit

namespace QuantumCircuit.RingShift

/-! ### Two copies of the ring -/

variable {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Two values of `Fin 2` that differ differ by `1`. -/
private theorem fin_two_eq_add_one {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

private theorem add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by
  revert a; decide

/-- The splitting of a configuration of two copies along a choice of copy `c s` at each site. -/
def copyEquiv (c : Fin N → Fin 2) :
    Config (fun _ : Fin N × Fin 2 ↦ α) ≃ Config (fun _ : Fin N ↦ α) × Config (fun _ : Fin N ↦ α)
    where
  toFun σ := (fun s ↦ σ (s, c s), fun s ↦ σ (s, c s + 1))
  invFun p v := if v.2 = c v.1 then p.1 v.1 else p.2 v.1
  left_inv σ := funext fun v ↦ by
    by_cases h : v.2 = c v.1
    · simp only [h, ite_true]
      exact congrArg σ (Prod.ext rfl h.symm)
    · simp only [h, ite_false]
      exact congrArg σ (Prod.ext rfl (fin_two_eq_add_one h).symm)
  right_inv p := Prod.ext (funext fun s ↦ by simp) (funext fun s ↦ by simp)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem copyEquiv_apply (c : Fin N → Fin 2) (σ : Config (fun _ : Fin N × Fin 2 ↦ α)) :
    copyEquiv c σ = (fun s ↦ σ (s, c s), fun s ↦ σ (s, c s + 1)) :=
  rfl

/-- The operator `X` on the copy `c s` at each site `s`, with the identity on the other copy. -/
noncomputable def lift (c : Fin N → Fin 2)
    (X : Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ) :
    Matrix (Config (fun _ : Fin N × Fin 2 ↦ α)) (Config (fun _ : Fin N × Fin 2 ↦ α)) ℂ :=
  (X ⊗ₖ (1 : Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ)).submatrix
    (copyEquiv c) (copyEquiv c)

variable (c : Fin N → Fin 2)
  {X Y : Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ}

theorem lift_mul : lift c (X * Y) = lift c X * lift c Y := by
  rw [lift, lift, lift, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype α] in
theorem lift_one : lift c (1 : Matrix (Config (fun _ : Fin N ↦ α)) _ ℂ) = 1 := by
  rw [lift, one_kronecker_one, submatrix_one_equiv]

omit [Fintype α] in
theorem lift_conjTranspose : lift c Xᴴ = (lift c X)ᴴ := by
  rw [lift, lift, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype α] in
theorem lift_add : lift c (X + Y) = lift c X + lift c Y := by
  rw [lift, lift, lift, add_kronecker]
  rfl

omit [Fintype α] in
theorem lift_smul (μ : ℂ) : lift c (μ • X) = μ • lift c X := by
  rw [lift, lift, smul_kronecker]
  rfl

theorem lift_mem_unitaryGroup (hX : X ∈ unitaryGroup _ ℂ) : lift c X ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← lift_conjTranspose, ← lift_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hX, lift_one]

/-- The operators on complementary copies commute. -/
theorem commute_lift_lift_add_one :
    Commute (lift c X) (lift (fun s ↦ c s + 1) Y) := by
  have he : ∀ σ, copyEquiv (α := α) (fun s ↦ c s + 1) σ = (copyEquiv c σ).swap := fun σ ↦
    Prod.ext rfl (funext fun s ↦ by
      simp only [copyEquiv_apply, Prod.snd_swap]
      exact congrArg σ (Prod.ext rfl (add_one_add_one (c s))))
  have hY : lift (fun s ↦ c s + 1) Y =
      ((1 : Matrix (Config (fun _ : Fin N ↦ α)) _ ℂ) ⊗ₖ Y).submatrix (copyEquiv c)
        (copyEquiv c) := by
    ext σ τ
    simp only [lift, submatrix_apply, kroneckerMap_apply, he]
    exact mul_comm _ _
  rw [hY, lift, Commute, SemiconjBy, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

omit [Fintype α] in
theorem lift_piKronecker (m : Fin N → Matrix α α ℂ) :
    lift c (piKronecker m) =
      piKronecker fun v : Fin N × Fin 2 ↦ if v.2 = c v.1 then m v.1 else 1 := by
  ext σ τ
  rw [lift, submatrix_apply, kroneckerMap_apply, ← piKronecker_one, piKronecker_apply,
    piKronecker_apply, piKronecker_apply, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fin.prod_univ_two]
  have key : ∀ (q : Fin 2) (a b : Fin 2 → α), m s (a q) (b q) * (1 : Matrix α α ℂ) (a (q + 1))
      (b (q + 1)) = (if (0 : Fin 2) = q then m s else 1) (a 0) (b 0) *
        (if (1 : Fin 2) = q then m s else 1) (a 1) (b 1) := by
    intro q a b
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · simp only [ite_true]
      rfl
    · simp only [ite_true]
      exact mul_comm _ _
  exact key (c s) (fun q ↦ σ (s, q)) (fun q ↦ τ (s, q))

/-- The site of the copy `c s` over the site `s`. -/
def site (c : Fin N → Fin 2) (s : Fin N) : Fin N × Fin 2 := (s, c s)

theorem lift_mem_supportedOperators {D : Finset (Fin N)} (hX : X ∈ supportedOperators _ D) :
    lift c X ∈ supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (D.image (site c)) := by
  induction hX using supportedOperators_induction with
  | prod m hm =>
    rw [lift_piKronecker]
    refine piKronecker_mem_supportedOperators fun v hv ↦ ?_
    split_ifs with h
    · exact hm v.1 fun h' ↦ hv (Finset.mem_image.mpr ⟨v.1, h', by rw [site, ← h]⟩)
    · rfl
  | add A B _ _ ihA ihB => rw [lift_add]; exact add_mem ihA ihB
  | smul μ A _ ih => rw [lift_smul]; exact SMulMemClass.smul_mem μ ih

/-- A lift of an operator on `D` is supported over `D`. -/
theorem lift_mem_supportedOperators_product {D : Finset (Fin N)}
    (hX : X ∈ supportedOperators _ D) :
    lift c X ∈ supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (D ×ˢ Finset.univ) :=
  supportedOperators_mono (fun v hv ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩) (lift_mem_supportedOperators c hX)

/-- The lift of an operator on `D` depends only on the copies chosen over `D`. -/
theorem lift_congr {c' : Fin N → Fin 2} {D : Finset (Fin N)} (hX : X ∈ supportedOperators _ D)
    (hc : ∀ s ∈ D, c s = c' s) : lift c X = lift c' X := by
  induction hX using supportedOperators_induction with
  | prod m hm =>
    rw [lift_piKronecker, lift_piKronecker]
    congr 1
    funext v
    by_cases hv : v.1 ∈ D
    · rw [hc v.1 hv]
    · simp only [hm v.1 hv, ite_self]
  | add A B _ _ ihA ihB => rw [lift_add, lift_add, ihA, ihB]
  | smul μ A _ ih => rw [lift_smul, lift_smul, ih]

/-- The lifts of a product operator to the two copies multiply to its product on both. -/
theorem lift_piKronecker_mul (m : Fin N → Matrix α α ℂ) :
    lift c (piKronecker m) * lift (fun s ↦ c s + 1) (piKronecker m) =
      piKronecker fun v : Fin N × Fin 2 ↦ m v.1 := by
  rw [lift_piKronecker, lift_piKronecker, piKronecker_mul]
  congr 1
  funext v
  by_cases h : v.2 = c v.1
  · simp [h]
  · simp [fin_two_eq_add_one h]


variable {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The cell `{r, r + 1}` of the ring. -/
abbrev cell (r : Fin N) : Finset (Fin N) := (Geometry.ring N).cell r

/-- The value of the rotation of `Fin N`. -/
theorem val_finRotate [NeZero N] (r : Fin N) :
    (finRotate N r).val = if r.val + 1 = N then 0 else r.val + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel (NeZero.one_le)).symm⟩
  rw [coe_finRotate]
  split_ifs with h₁ h₂ h₂ <;> simp_all [Fin.ext_iff]

/-- The copy that switches to the second copy at the site `0`. -/
def cStar : Fin N → Fin 2 := fun s ↦ if s.val = 0 then 1 else 0

/-- The lift of a gate `P` on the cell `{r, r + 1}` of the ring to the chain of `2N` sites:
both lifts if the cell is not the closing cell `{N - 1, 0}`, and the lift to the sites
`N - 1, N` of the chain otherwise. -/
noncomputable def liftGate (g : Fin N × Matrix (Config (fun _ : Fin N ↦ α))
    (Config (fun _ : Fin N ↦ α)) ℂ) :
    Matrix (Config (fun _ : Fin N × Fin 2 ↦ α)) (Config (fun _ : Fin N × Fin 2 ↦ α)) ℂ :=
  if g.1.val + 1 = N then lift cStar g.2 else lift 0 g.2 * lift 1 g.2

/-- A choice of copies is adapted to the cell `{r, r + 1}` when it lifts the cell to a cell of
the chain. -/
def Adapted (c : Fin N → Fin 2) (r : Fin N) : Prop :=
  if r.val + 1 = N then c r = 0 ∧ c (finRotate N r) = 1 else c r = c (finRotate N r)

variable {c : Fin N → Fin 2}
  {P Y : Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ}

theorem liftGate_eq [NeZero N] (hN : 2 ≤ N) {r : Fin N} (hP : P ∈ supportedOperators _ (cell r))
    (hPu : P ∈ unitaryGroup _ ℂ) (hc : Adapted c r) :
    ∃ E, E ∈ unitaryGroup _ ℂ ∧ (∀ Z, Commute E (lift c Z)) ∧ liftGate (r, P) = lift c P * E := by
  have hcell : ∀ s, s ∈ cell r ↔ s = r ∨ s = finRotate N r := fun s ↦ by
    change s ∈ ({r, finRotate N r} : Finset (Fin N)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
  unfold Adapted at hc
  dsimp only [liftGate]
  split_ifs at hc ⊢ with hw
  · refine ⟨1, one_mem _, fun Z ↦ Commute.one_left _, ?_⟩
    rw [Matrix.mul_one]
    refine lift_congr cStar hP fun s hs ↦ ?_
    rcases (hcell s).mp hs with rfl | rfl
    · rw [hc.1, cStar, ite_eq_right (by omega)]
    · rw [hc.2, cStar, ite_eq_left (by rw [val_finRotate, ite_eq_left hw])]
  · refine ⟨lift (fun s ↦ c s + 1) P, lift_mem_unitaryGroup _ hPu,
      fun Z ↦ (commute_lift_lift_add_one c).symm, ?_⟩
    have hq : ∀ s ∈ cell r, c s = c r := fun s hs ↦ by
      rcases (hcell s).mp hs with rfl | rfl
      · rfl
      · exact hc.symm
    rcases Fin.exists_fin_two.mp ⟨c r, rfl⟩ with h | h
    · rw [lift_congr (c := 0) (c' := c) hP fun s hs ↦ by rw [hq s hs, h]; rfl,
        lift_congr (c := 1) (c' := fun s ↦ c s + 1) hP fun s hs ↦ by rw [hq s hs, h]; rfl]
    · rw [lift_congr (c := 1) (c' := c) hP fun s hs ↦ by rw [hq s hs, h]; rfl,
        lift_congr (c := 0) (c' := fun s ↦ c s + 1) hP fun s hs ↦ by rw [hq s hs, h]; rfl]
      exact (commute_lift_lift_add_one c (X := P) (Y := P)).eq.symm

theorem liftGate_mem_unitaryGroup (r : Fin N) (hPu : P ∈ unitaryGroup _ ℂ) :
    liftGate (r, P) ∈ unitaryGroup _ ℂ := by
  unfold liftGate
  split_ifs
  · exact lift_mem_unitaryGroup _ hPu
  · exact mul_mem (lift_mem_unitaryGroup _ hPu) (lift_mem_unitaryGroup _ hPu)

theorem liftGate_mem_supportedOperators {r : Fin N} {D : Finset (Fin N)}
    (hP : P ∈ supportedOperators _ D) :
    liftGate (r, P) ∈ supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (D ×ˢ Finset.univ) := by
  unfold liftGate
  split_ifs
  · exact lift_mem_supportedOperators_product _ hP
  · exact mul_mem (lift_mem_supportedOperators_product _ hP)
      (lift_mem_supportedOperators_product _ hP)

/-- **Lifting commutes with conjugation by a layer.** Conjugating the lift of `Y` by the lifts of
gates on disjoint cells of the ring is the lift of the conjugate of `Y`, when the choice of
copies is adapted to the cells meeting the support of `Y`. -/
theorem conjTranspose_prod_liftGate_mul_mul [NeZero N] (hN : 2 ≤ N) (c : Fin N → Fin 2) :
    ∀ (F : List (Fin N × Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ)),
      (∀ g ∈ F, g.2 ∈ supportedOperators _ (cell g.1) ∧ g.2 ∈ unitaryGroup _ ℂ) →
      F.Pairwise (fun g h ↦ Disjoint (cell g.1) (cell h.1)) → ∀ {R : Finset (Fin N)},
      (∀ g ∈ F, ¬Disjoint (cell g.1) R → Adapted c g.1) → ∀ {Y}, Y ∈ supportedOperators _ R →
      ((F.map liftGate).prod)ᴴ * lift c Y * (F.map liftGate).prod =
        lift c (((F.map Prod.snd).prod)ᴴ * Y * (F.map Prod.snd).prod)
  | [], _, _, _, _, Y, _ => by simp
  | g :: F, hF, hp, R, hc, Y, hY => by
    obtain ⟨r, P⟩ := g
    obtain ⟨hP, hPu⟩ := hF (r, P) List.mem_cons_self
    have hF' := fun h hh ↦ hF h (List.mem_cons_of_mem _ hh)
    simp only [List.map_cons, List.prod_cons, conjTranspose_mul_mul_mul]
    by_cases hd : Disjoint (cell r) R
    · rw [conjTranspose_mul_mul_of_commute (liftGate_mem_unitaryGroup r hPu)
        (commute_of_mem_supportedOperators_of_disjoint (liftGate_mem_supportedOperators hP)
          (lift_mem_supportedOperators c hY) ?_),
        conjTranspose_mul_mul_of_commute hPu
          (commute_of_mem_supportedOperators_of_disjoint hP hY hd)]
      · exact conjTranspose_prod_liftGate_mul_mul hN c F hF' hp.of_cons
          (fun h hh ↦ hc h (List.mem_cons_of_mem _ hh)) hY
      · refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv'
        exact Finset.disjoint_left.mp hd (Finset.mem_product.mp hv).1 hs
    · obtain ⟨E, hE, hEc, hlift⟩ := liftGate_eq hN hP hPu (hc (r, P) List.mem_cons_self hd)
      rw [hlift, conjTranspose_mul_mul_mul, ← lift_conjTranspose, ← lift_mul, ← lift_mul,
        conjTranspose_mul_mul_of_commute hE (hEc _)]
      refine conjTranspose_prod_liftGate_mul_mul hN c F hF' hp.of_cons (fun h hh hhR ↦ ?_)
        (mul_mem (mul_mem (star_mem (supportedOperators_mono Finset.subset_union_right hP))
          (supportedOperators_mono Finset.subset_union_left hY))
          (supportedOperators_mono Finset.subset_union_right hP))
      refine hc h (List.mem_cons_of_mem _ hh) fun hhR' ↦ hhR ?_
      exact Finset.disjoint_union_right.mpr ⟨hhR', (List.rel_of_pairwise_cons hp hh).symm⟩

/-- Conjugating the lift of `Y` by the onsite unitaries on both copies is the lift of the
conjugate of `Y`. -/
theorem conjTranspose_piKronecker_mul_lift_mul (c : Fin N → Fin 2) {u : Fin N → Matrix α α ℂ}
    (hu : ∀ s, u s ∈ unitaryGroup α ℂ) (Z : Matrix (Config (fun _ : Fin N ↦ α)) _ ℂ) :
    (piKronecker fun v : Fin N × Fin 2 ↦ u v.1)ᴴ * lift c Z *
        piKronecker (fun v : Fin N × Fin 2 ↦ u v.1) =
      lift c ((piKronecker u)ᴴ * Z * piKronecker u) := by
  rw [← lift_piKronecker_mul c u, conjTranspose_mul_mul_mul, ← lift_conjTranspose c,
    ← lift_mul c, ← lift_mul c, conjTranspose_mul_mul_of_commute (lift_mem_unitaryGroup _
      (piKronecker_mem_unitaryGroup hu)) (commute_lift_lift_add_one c).symm]

/-! ### Positions on the chain -/

/-- The position `s + N q` on the chain of `2N` sites of the copy `q` of the site `s`. -/
def pos (N : ℕ) (v : Fin N × Fin 2) : ℕ := v.1.val + N * v.2.val

/-- The sites of the chain at positions at most `b`. -/
def chainLeft (N b : ℕ) : Finset (Fin N × Fin 2) := Finset.univ.filter fun v ↦ pos N v ≤ b

/-- The copies `cA a` place the ring at the positions `a, …, a + N - 1` of the chain. -/
def cA (a : ℕ) : Fin N → Fin 2 := fun s ↦ if a ≤ s.val then 0 else 1

/-- The sites of the ring placed by `c` at positions from `x` to `y`. -/
def ringWin (c : Fin N → Fin 2) (x y : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun s ↦ x ≤ pos N (site c s) ∧ pos N (site c s) ≤ y

/-- Every element of `Fin 2` has value `0` or `1`. -/
theorem val_fin_two (q : Fin 2) : q.val = 0 ∨ q.val = 1 := by omega

/-- Neighbours on the ring sit at neighbouring positions, except across the seam. -/
theorem pos_cA_finRotate [NeZero N] {a : ℕ} (ha : a ≤ N) (r : Fin N) :
    pos N (site (cA a) (finRotate N r)) = pos N (site (cA a) r) + 1 ∨
      (pos N (site (cA a) r) + 1 = a + N ∧ pos N (site (cA a) (finRotate N r)) = a) := by
  simp only [pos, site, cA, val_finRotate]
  have := r.isLt
  split_ifs <;> simp <;> omega

/-- A choice of copies placing the two sites of a cell at neighbouring positions is adapted to
the cell. -/
theorem adapted_of_pos [NeZero N] {c : Fin N → Fin 2} {r : Fin N}
    (h : pos N (site c (finRotate N r)) = pos N (site c r) + 1) : Adapted c r := by
  simp only [pos, site, val_finRotate] at h
  unfold Adapted
  have := r.isLt
  rcases val_fin_two (c r) with h₁ | h₁ <;> rcases val_fin_two (c (finRotate N r)) with h₂ | h₂ <;>
    rw [h₁, h₂] at h <;> split_ifs at h ⊢ <;> simp only [Fin.ext_iff, h₁, h₂] <;> omega

/-- The cells meeting a window of the ring away from the seam are adapted and lie in the window
grown by one position at each end. -/
theorem adapted_of_not_disjoint [NeZero N] {a x y : ℕ} (ha : a ≤ N) (hx : a + 1 ≤ x)
    (hy : y + 2 ≤ a + N) {r : Fin N} (hr : ¬Disjoint (cell r) (ringWin (cA a) x y)) :
    Adapted (cA a) r ∧ cell r ⊆ ringWin (cA a) (x - 1) (y + 1) := by
  obtain ⟨s, hs, hsW⟩ := Finset.not_disjoint_iff.mp hr
  have hcell : ∀ s, s ∈ cell r ↔ s = r ∨ s = finRotate N r := fun s ↦ by
    change s ∈ ({r, finRotate N r} : Finset (Fin N)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
  simp only [ringWin, Finset.mem_filter, Finset.mem_univ, true_and] at hsW
  rcases pos_cA_finRotate ha r with h | ⟨h₁, h₂⟩
  · refine ⟨adapted_of_pos h, fun t ht ↦ ?_⟩
    simp only [ringWin, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (hcell s).mp hs with rfl | rfl <;> rcases (hcell t).mp ht with rfl | rfl <;> omega
  · exfalso
    rcases (hcell s).mp hs with rfl | rfl <;> omega

/-- The lifted gate as a list of gates on cells of the chain, with their supports. -/
noncomputable def liftParts (g : Fin N × Matrix (Config (fun _ : Fin N ↦ α))
    (Config (fun _ : Fin N ↦ α)) ℂ) :
    List (Finset (Fin N × Fin 2) ×
      Matrix (Config (fun _ : Fin N × Fin 2 ↦ α)) (Config (fun _ : Fin N × Fin 2 ↦ α)) ℂ) :=
  if g.1.val + 1 = N then [((cell g.1).image (site cStar), lift cStar g.2)]
  else [((cell g.1).image (site 0), lift 0 g.2), ((cell g.1).image (site 1), lift 1 g.2)]

theorem prod_liftParts : ∀ F : List (Fin N × Matrix (Config (fun _ : Fin N ↦ α))
    (Config (fun _ : Fin N ↦ α)) ℂ),
    ((F.flatMap liftParts).map Prod.snd).prod = (F.map liftGate).prod
  | [] => rfl
  | g :: F => by
    rw [List.flatMap_cons, List.map_append, List.prod_append, prod_liftParts F, List.map_cons,
      List.prod_cons]
    unfold liftParts liftGate
    split_ifs <;> simp

/-- A cell whose two sites sit at neighbouring positions is inside the left part of the chain
grown by one position as soon as it meets it. -/
private theorem image_subset_chainLeft [NeZero N] {c : Fin N → Fin 2} {r : Fin N}
    (h : pos N (site c (finRotate N r)) = pos N (site c r) + 1) {b : ℕ}
    (hb : ¬Disjoint ((cell r).image (site c)) (chainLeft N b)) :
    (cell r).image (site c) ⊆ chainLeft N (b + 1) := by
  have hcell : ∀ s, s ∈ cell r ↔ s = r ∨ s = finRotate N r := fun s ↦ by
    change s ∈ ({r, finRotate N r} : Finset (Fin N)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨v, hv, hvb⟩ := Finset.not_disjoint_iff.mp hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
  intro w hw
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
  simp only [chainLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hvb ⊢
  rcases (hcell s).mp hs with rfl | rfl <;> rcases (hcell t).mp ht with rfl | rfl <;> omega

theorem liftParts_spec [NeZero N] (hN : 2 ≤ N) {r : Fin N}
    (hP : P ∈ supportedOperators _ (cell r)) (hPu : P ∈ unitaryGroup _ ℂ) :
    ∀ p ∈ liftParts (r, P), p.2 ∈ supportedOperators _ p.1 ∧ p.2 ∈ unitaryGroup _ ℂ ∧
      p.1 ⊆ cell r ×ˢ Finset.univ ∧
      ∀ b, ¬Disjoint p.1 (chainLeft N b) → p.1 ⊆ chainLeft N (b + 1) := by
  have himage (c : Fin N → Fin 2) : (cell r).image (site c) ⊆ cell r ×ˢ Finset.univ :=
    fun v hv ↦ by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩
  have hpos (c : Fin N → Fin 2) (hc : ∀ s, c s = c r) (hw : ¬r.val + 1 = N) :
      pos N (site c (finRotate N r)) = pos N (site c r) + 1 := by
    simp only [pos, site, val_finRotate, ite_eq_right hw, hc]
    omega
  intro p hp
  unfold liftParts at hp
  split_ifs at hp with hw <;> dsimp only at hw
  · rw [List.mem_singleton] at hp
    subst hp
    refine ⟨lift_mem_supportedOperators _ hP, lift_mem_unitaryGroup _ hPu, himage _,
      fun b ↦ image_subset_chainLeft ?_⟩
    have h0 : (finRotate N r).val = 0 := by rw [val_finRotate, ite_eq_left hw]
    have hr0 : r.val ≠ 0 := by omega
    simp only [pos, site, cStar, h0, ite_eq_right hr0, ite_true]
    simp
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨lift_mem_supportedOperators _ hP, lift_mem_unitaryGroup _ hPu, himage _,
        fun b ↦ image_subset_chainLeft (hpos 0 (fun _ ↦ rfl) hw)⟩
    · exact ⟨lift_mem_supportedOperators _ hP, lift_mem_unitaryGroup _ hPu, himage _,
        fun b ↦ image_subset_chainLeft (hpos 1 (fun _ ↦ rfl) hw)⟩

theorem pairwise_flatMap_liftParts [NeZero N] (hN : 2 ≤ N)
    (F : List (Fin N × Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ))
    (hF : ∀ g ∈ F, g.2 ∈ supportedOperators _ (cell g.1) ∧ g.2 ∈ unitaryGroup _ ℂ)
    (hp : F.Pairwise (fun g h ↦ Disjoint (cell g.1) (cell h.1))) :
    (F.flatMap liftParts).Pairwise (fun p q ↦ Disjoint p.1 q.1) := by
  refine List.pairwise_flatMap.mpr
    ⟨fun g _ ↦ ?_, hp.imp_of_mem fun {g h} hg hh hgh p hpg q hqh ↦ ?_⟩
  · unfold liftParts
    split_ifs
    · exact List.pairwise_singleton _ _
    · refine List.pairwise_pair.mpr (Finset.disjoint_left.mpr fun v hv hv' ↦ ?_)
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hv'
      exact absurd (congrArg Prod.snd ht) (by simp [site])
  · obtain ⟨r, P⟩ := g
    obtain ⟨r', P'⟩ := h
    have h₁ := (liftParts_spec hN (hF _ hg).1 (hF _ hg).2 p hpg).2.2.1
    have h₂ := (liftParts_spec hN (hF _ hh).1 (hF _ hh).2 q hqh).2.2.1
    refine Finset.disjoint_left.mpr fun v hv hv' ↦ ?_
    exact Finset.disjoint_left.mp hgh (Finset.mem_product.mp (h₁ hv)).1
      (Finset.mem_product.mp (h₂ hv')).1

/-! ### Layers of a circuit on the ring and their lifts -/

variable [NeZero N]

/-- The gates of a layer on the ring at the Kraus index `i`, placed on their cells. -/
noncomputable def layerGates (L : Layer (Geometry.ring N) KrausGate (fun _ ↦ α) (fun _ ↦ α))
    (i : L.Index) :
    List (Fin N × Matrix (Config (fun _ : Fin N ↦ α)) (Config (fun _ : Fin N ↦ α)) ℂ) :=
  (Finset.univ : Finset L.cells).toList.map fun b : L.cells ↦
    ((b : Fin N), place ((Geometry.ring N).cell b) (KrausGate.ev (L.gate b) (i.1 b)))

open Classical in
/-- The lift of a layer on the ring to the chain of `2N` sites: the lifts of its gates, and its
onsite unitaries on both copies. -/
noncomputable def chainLayer (L : Layer (Geometry.ring N) KrausGate (fun _ ↦ α) (fun _ ↦ α)) :
    Matrix (Config (fun _ : Fin N × Fin 2 ↦ α)) (Config (fun _ : Fin N × Fin 2 ↦ α)) ℂ :=
  if h : Nonempty L.Index then
    ((layerGates L h.some).map liftGate).prod *
      piKronecker fun v : Fin N × Fin 2 ↦ L.onsiteOp h.some v.1
  else 1

variable {L : Layer (Geometry.ring N) KrausGate (fun _ ↦ α) (fun _ ↦ α)}

omit [NeZero N] in
theorem kraus_eq_layerGates (i : L.Index) :
    L.kraus KrausGate.ev i =
      ((layerGates L i).map Prod.snd).prod * piKronecker (L.onsiteOp i) := by
  rw [Layer.kraus_eq_prod_place_mul_piKronecker KrausGate.ev L Finset.univ.toList
    (Finset.nodup_toList _) (fun b ↦ Finset.mem_toList.mpr (Finset.mem_univ b)) i, layerGates,
    List.map_map]
  rfl

omit [NeZero N] in
theorem layerGates_spec (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) (i : L.Index) :
    ∀ g ∈ layerGates L i, g.2 ∈ supportedOperators _ (cell g.1) ∧ g.2 ∈ unitaryGroup _ ℂ := by
  intro g hg
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
  have hu := (hL.1 b).2 (i.1 b)
  exact ⟨place_mem_supportedOperators _, place_mem_unitaryGroup
    (mem_unitaryGroup_iff'.mpr hu.1)⟩

omit [NeZero N] in
theorem pairwise_layerGates (i : L.Index) :
    (layerGates L i).Pairwise (fun g h ↦ Disjoint (cell g.1) (cell h.1)) := by
  refine List.pairwise_map.mpr ((Finset.nodup_toList _).imp fun {b b'} hbb' ↦ ?_)
  exact L.pairwiseDisjoint b.property b'.property fun h ↦ hbb' (Subtype.ext h)

omit [NeZero N] in
theorem depth_eq_one_of_mem_layerGates (i : L.Index) {g} (hg : g ∈ layerGates L i) :
    L.depth = 1 := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hg
  exact ite_eq_left ⟨b, Finset.mem_filter.mpr ⟨b.property, Nat.one_pos⟩⟩

omit [NeZero N] in
theorem chainLayer_mem_unitaryGroup (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) :
    chainLayer L ∈ unitaryGroup _ ℂ := by
  unfold chainLayer
  split_ifs with h
  · refine mul_mem (list_prod_mem fun W hW ↦ ?_) (piKronecker_mem_unitaryGroup fun v ↦
      Layer.onsiteOp_mem_unitaryGroup hL _ _)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hW
    exact liftGate_mem_unitaryGroup g.1 (layerGates_spec hL _ g hg).2
  · exact one_mem _

/-- **The light cone of a lifted layer.** Conjugation by a lifted layer grows the left part
of the chain by at most one position. -/
theorem chainLayer_mem_supportedOperators (hN : 2 ≤ N)
    (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary) {b : ℕ} {Z}
    (hZ : Z ∈ supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (chainLeft N b)) :
    (chainLayer L)ᴴ * Z * chainLayer L ∈
      supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (chainLeft N (b + L.depth)) := by
  unfold chainLayer
  split_ifs with h
  · rw [conjTranspose_mul_mul_mul, conjTranspose_piKronecker]
    have hu := fun v : Fin N × Fin 2 ↦ Layer.onsiteOp_mem_unitaryGroup hL h.some v.1
    suffices hA : ((layerGates L h.some).map liftGate).prodᴴ * Z *
        ((layerGates L h.some).map liftGate).prod ∈
          supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (chainLeft N (b + L.depth)) by
      have h₁ := piKronecker_mul_mul_conjTranspose_mem_supportedOperators
        (m := fun v : Fin N × Fin 2 ↦ (L.onsiteOp h.some v.1)ᴴ) (fun v _ ↦ by
          rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose]
          exact mem_unitaryGroup_iff'.mp (hu v)) hA
      simpa only [conjTranspose_piKronecker, conjTranspose_conjTranspose] using h₁
    rw [← prod_liftParts]
    have hspec := layerGates_spec hL h.some
    refine conjTranspose_list_prod_mul_mul_mem_supportedOperators _ (fun p hp ↦ ?_)
      (pairwise_flatMap_liftParts hN _ hspec (pairwise_layerGates _))
      (fun v hv ↦ ?_) (fun p hp hpb ↦ ?_) hZ
    · obtain ⟨g, hg, hpg⟩ := List.mem_flatMap.mp hp
      exact ⟨(liftParts_spec hN (hspec g hg).1 (hspec g hg).2 p hpg).1,
        (liftParts_spec hN (hspec g hg).1 (hspec g hg).2 p hpg).2.1⟩
    · simp only [chainLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    · obtain ⟨g, hg, hpg⟩ := List.mem_flatMap.mp hp
      rw [depth_eq_one_of_mem_layerGates _ hg]
      exact (liftParts_spec hN (hspec g hg).1 (hspec g hg).2 p hpg).2.2.2 b hpb
  · simpa using supportedOperators_mono (fun v hv ↦ by
      simp only [chainLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega) hZ

omit [NeZero N] in
theorem ringWin_mono {c : Fin N → Fin 2} {x y x' y' : ℕ} (hx : x' ≤ x) (hy : y ≤ y') :
    ringWin c x y ⊆ ringWin c x' y' := fun s hs ↦ by
  simp only [ringWin, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  omega

/-- **One layer, on the ring and on the chain.** Away from the seam, conjugation by a layer
grows a window of the ring by its depth at each end, and lifting to the chain commutes with
conjugation by the layer. -/
theorem layer_step (hN : 2 ≤ N) (hL : L.Forall KrausGate.ev KrausFamily.IsUnitary)
    (i : L.Index) {a x y : ℕ} (ha : a ≤ N) (hx : a + L.depth ≤ x) (hy : y + 1 + L.depth ≤ a + N)
    {Y} (hY : Y ∈ supportedOperators (fun _ : Fin N ↦ α) (ringWin (cA a) x y)) :
    (L.kraus KrausGate.ev i)ᴴ * Y * L.kraus KrausGate.ev i ∈
        supportedOperators _ (ringWin (cA a) (x - L.depth) (y + L.depth)) ∧
      (chainLayer L)ᴴ * lift (cA a) Y * chainLayer L =
        lift (cA a) ((L.kraus KrausGate.ev i)ᴴ * Y * L.kraus KrausGate.ev i) := by
  have hspec := layerGates_spec hL i
  have hmeet : ∀ g ∈ layerGates L i, ¬Disjoint (cell g.1) (ringWin (cA a) x y) →
      Adapted (cA a) g.1 ∧ cell g.1 ⊆ ringWin (cA a) (x - L.depth) (y + L.depth) :=
    fun g hg hd ↦ by
      have h1 := depth_eq_one_of_mem_layerGates i hg
      rw [h1] at hx hy ⊢
      exact adapted_of_not_disjoint ha hx (by omega) hd
  have hu := Layer.onsiteOp_mem_unitaryGroup hL i
  rw [kraus_eq_layerGates, conjTranspose_mul_mul_mul]
  constructor
  · have hG := conjTranspose_list_prod_mul_mul_mem_supportedOperators
      ((layerGates L i).map fun g ↦ (cell g.1, g.2))
      (fun g hg ↦ by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact hspec g' hg')
      (List.pairwise_map.mpr (pairwise_layerGates i)) (ringWin_mono (Nat.sub_le _ _) le_self_add)
      (fun g hg hd ↦ by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (hmeet g' hg' hd).2) hY
    rw [show ((layerGates L i).map fun g ↦ (cell g.1, g.2)).map Prod.snd =
      (layerGates L i).map Prod.snd by rw [List.map_map]; rfl] at hG
    have h₁ := piKronecker_mul_mul_conjTranspose_mem_supportedOperators
      (m := fun s ↦ (L.onsiteOp i s)ᴴ) (fun s _ ↦ by
        rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff'.mp (hu s)) hG
    simpa only [conjTranspose_piKronecker, conjTranspose_conjTranspose] using h₁
  · have hi : i = (⟨i⟩ : Nonempty L.Index).some :=
      @Subsingleton.elim _
        (Layer.nonempty_unique_index_of_forall_isUnitary hL).some.instSubsingleton _ _
    have hne : Nonempty L.Index := ⟨i⟩
    unfold chainLayer
    rw [dite_eq_left_of_eq_true (eq_true hne), conjTranspose_mul_mul_mul, ← hi,
      conjTranspose_prod_liftGate_mul_mul hN (cA a) _ hspec (pairwise_layerGates i)
        (fun g hg hd ↦ (hmeet g hg hd).1) hY,
      conjTranspose_piKronecker_mul_lift_mul _ hu]

/-! ### Circuits on the ring and their lifts -/

/-- The lift of a list of layers on the ring to the chain of `2N` sites. -/
noncomputable def chainProd :
    List (Layer (Geometry.ring N) KrausGate (fun _ ↦ α) (fun _ ↦ α)) →
      Matrix (Config (fun _ : Fin N × Fin 2 ↦ α)) (Config (fun _ : Fin N × Fin 2 ↦ α)) ℂ
  | [] => 1
  | L :: Ls => chainProd Ls * chainLayer L

/-- Conjugation is unchanged by a phase.

This lemma is a candidate for QICLean's `Circuit/Core`. -/
theorem conjTranspose_smul_mul_mul {ι : Type*} [Fintype ι] {μ : ℂ} (hμ : ‖μ‖ = 1)
    (A Y : Matrix ι ι ℂ) : (μ • A)ᴴ * Y * (μ • A) = Aᴴ * Y * A := by
  have h : star μ * μ = 1 := Complex.star_mul_self_of_norm_eq_one hμ
  have h' : μ * star μ = 1 := by rw [mul_comm]; exact h
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h', one_smul]

/-- **A circuit on the ring and its lift to the chain.** The lift is unitary; conjugation by it
grows the left part of the chain by the depth; and away from the seam, lifting commutes with
conjugation by the circuit, which grows a window of the ring by the depth at each end. -/
theorem circuit_step (hN : 2 ≤ N) :
    ∀ (Ls : List (Layer (Geometry.ring N) KrausGate (fun _ ↦ α) (fun _ ↦ α)))
      (c : UnitaryCircuit (Geometry.ring N) (fun _ : Fin N ↦ α)), c.layers = Ls →
      chainProd Ls ∈ unitaryGroup _ ℂ ∧
      (∀ b Z, Z ∈ supportedOperators (fun _ : Fin N × Fin 2 ↦ α) (chainLeft N b) →
        (chainProd Ls)ᴴ * Z * chainProd Ls ∈ supportedOperators _ (chainLeft N (b + c.depth))) ∧
      ∀ a x y Y, a ≤ N → a + c.depth ≤ x → y + 1 + c.depth ≤ a + N →
        Y ∈ supportedOperators (fun _ : Fin N ↦ α) (ringWin (cA a) x y) →
        c.opᴴ * Y * c.op ∈ supportedOperators _ (ringWin (cA a) (x - c.depth) (y + c.depth)) ∧
          (chainProd Ls)ᴴ * lift (cA a) Y * chainProd Ls = lift (cA a) (c.opᴴ * Y * c.op)
  | [], c, hc => by
    have hd : c.depth = 0 := by rw [c.depth_eq_sum, hc]; rfl
    refine ⟨one_mem _, fun b Z hZ ↦ by simpa [chainProd, hd] using hZ,
      fun a x y Y _ _ _ hY ↦ ?_⟩
    rw [UnitaryCircuit.op_eq_smul_one hc, conjTranspose_smul_mul_mul c.norm_phase, hd]
    simpa [chainProd] using hY
  | L :: Ls, c, hc => by
    have hL := c.isUnitary L (hc ▸ List.mem_cons_self)
    obtain ⟨i⟩ := c.nonempty_index L (hc ▸ List.mem_cons_self)
    have htail : c.tail.layers = Ls := by
      change c.layers.tail = Ls
      rw [hc, List.tail_cons]
    have hd : c.depth = L.depth + c.tail.depth := by
      rw [c.depth_eq_sum, c.tail.depth_eq_sum, hc, htail, List.map_cons, List.sum_cons]
    obtain ⟨hU, hZ, hY⟩ := circuit_step hN Ls c.tail htail
    refine ⟨mul_mem hU (chainLayer_mem_unitaryGroup hL), fun b Z hZ' ↦ ?_,
      fun a x y Y ha hx hy hY' ↦ ?_⟩
    · have h₁ := chainLayer_mem_supportedOperators hN hL (hZ b Z hZ')
      rw [chainProd, conjTranspose_mul_mul_mul, hd, add_comm L.depth, ← add_assoc]
      exact h₁
    · rw [hd] at hx hy ⊢
      rw [UnitaryCircuit.op_eq_tail_op_mul hc i, conjTranspose_mul_mul_mul, chainProd,
        conjTranspose_mul_mul_mul]
      obtain ⟨h₁, h₂⟩ := hY a x y Y ha (by omega) (by omega) hY'
      obtain ⟨h₃, h₄⟩ := layer_step hN hL i ha (x := x - c.tail.depth)
        (y := y + c.tail.depth) (by omega) (by omega) h₁
      refine ⟨supportedOperators_mono (ringWin_mono (by omega) (by omega)) h₃, ?_⟩
      rw [h₂, h₄]

/-! ### The ring shift -/

omit [NeZero N] [Fintype α] in
theorem lift_piKronecker_update (c : Fin N → Fin 2) (s : Fin N) (M : Matrix α α ℂ) :
    lift c (piKronecker (Function.update (fun _ ↦ (1 : Matrix α α ℂ)) s M)) =
      piKronecker (Function.update (fun _ ↦ (1 : Matrix α α ℂ)) (s, c s) M) := by
  rw [lift_piKronecker]
  congr 1
  funext w
  obtain ⟨t, q⟩ := w
  simp only [Function.update_apply, Prod.ext_iff]
  split_ifs <;> simp_all

omit [NeZero N] in
theorem piKronecker_update_mem (v : Fin N × Fin 2) (M : Matrix α α ℂ) {D : Finset (Fin N × Fin 2)}
    (hv : v ∈ D) :
    piKronecker (Function.update (fun _ ↦ (1 : Matrix α α ℂ)) v M) ∈
      supportedOperators (fun _ : Fin N × Fin 2 ↦ α) D :=
  piKronecker_mem_supportedOperators fun _ hw ↦
    Function.update_of_ne (ne_of_mem_of_not_mem hv hw).symm _ _

omit [NeZero N] in
theorem mem_ringWin_iff {c : Fin N → Fin 2} {x y : ℕ} {s : Fin N} :
    s ∈ ringWin c x y ↔ x ≤ pos N (site c s) ∧ pos N (site c s) ≤ y := by
  simp [ringWin]

omit [NeZero N] in
theorem mem_chainLeft_iff {b : ℕ} {v : Fin N × Fin 2} : v ∈ chainLeft N b ↔ pos N v ≤ b := by
  simp [chainLeft]

omit [NeZero N] in
theorem pos_site_cA {a : ℕ} {s : Fin N} (h : a ≤ s.val) : pos N (site (cA a) s) = s.val := by
  simp [pos, site, cA, h]

theorem val_finRotate_symm {s : Fin N} (hs : s.val ≠ 0) :
    ((finRotate N).symm s).val + 1 = s.val := by
  have h := val_finRotate ((finRotate N).symm s)
  rw [Equiv.apply_symm_apply] at h
  split_ifs at h <;> omega


end QuantumCircuit.RingShift
