/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.GInjective
public import TNLean.MPS.ParentHamiltonian.Periodic.VaryingRingUniqueness

/-!
# G-injective chains with a different representation on each bond

Schuch, Cirac and Pérez-García define `G`-injective matrix product states with one representation
`U_g` on all bonds and remark that a different representation can be attached to each bond
(arXiv:1001.3807, `Papers/1001.3807/paper_v3.tex`, lines 919–921). Here the tensor at a site is a
family of rectangular matrices `A^x`, the group acts on the left and on the right bond by two
representations `U` and `U'`, and `G`-injectivity is the general predicate
`TNLean.PEPS.IsGInjective` for the map `X ↦ (tr[A^x X])_x` on the linear maps from the left to the
right bond space.

## Main results

* `MPSTensor.isGInjective_rectangularSiteMap_iff`: the tensor is `G`-injective if and only if the
  matrices `A^x` span the matrices that intertwine `U` and `U'`.
* `MPSTensor.ker_hamiltonian_eq_span_ringClosure_of_isGInjective`: on a ring of `G`-injective
  tensors, the ground space of the parent Hamiltonian of every range `L ≥ 2` is spanned by the
  matrix product vectors with the closures `U_g`, and its dimension is the number of irreducible
  representations that occur on a bond.

**Scope restriction (equal irreducible representations):** the same irreducible representations are
assumed to occur on all bonds, which the remark of the source does not say; see
`docs/paper-gaps/scp10_bond_dependent_representations.tex`. The assumption holds if there is one
representation, or if all representations are semi-regular
(`Representation.irreducibleCharacters_eq_leftRegular_of_isSemiRegular`). Without it the products of
two `G`-injective tensors need not span the intertwining matrices: an irreducible representation
that is missing on the middle bond does not occur in them.
-/

@[expose] public section

open Matrix Representation TNLean.PEPS
open scoped ComplexOrder

namespace MPSTensor

section SiteMap

variable {G : Type*} [Group G] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {X : Type*}

/-- The map `𝒫(A)` from the virtual to the physical system of a site with two bond spaces:
`M ↦ ∑_x tr[A^x M] |x⟩`. Source: arXiv:1001.3807, equation `eq:P-of-B`, lines 501–510. -/
noncomputable def rectangularSiteMap (A : X → Matrix m n ℂ) :
    ((m → ℂ) →ₗ[ℂ] (n → ℂ)) →ₗ[ℂ] (X → ℂ) :=
  LinearMap.pi fun x ↦ (Matrix.traceLinearMap m ℂ ℂ).comp
    ((mulLeftLinearMap m ℂ (A x)).comp LinearMap.toMatrix'.toLinearMap)

omit [DecidableEq n] in
theorem rectangularSiteMap_apply (A : X → Matrix m n ℂ) (M : (m → ℂ) →ₗ[ℂ] (n → ℂ)) (x : X) :
    rectangularSiteMap A M x = (A x * LinearMap.toMatrix' M).trace := rfl

/-- **`G`-injectivity with two different representations.** The tensor is `G`-injective if and only
if its matrices span the matrices that intertwine the representations on the two bonds. -/
theorem isGInjective_rectangularSiteMap_iff [Finite G] (U : G →* Matrix m m ℂ)
    (U' : G →* Matrix n n ℂ) (A : X → Matrix m n ℂ) :
    IsGInjective (linHom (mulVecRepresentation U) (mulVecRepresentation U'))
        (rectangularSiteMap A) ↔
      Submodule.span ℂ (Set.range A) = intertwiningMatrices U U' := by
  have := Fintype.ofFinite G
  have hconj (g : G) (M : (m → ℂ) →ₗ[ℂ] (n → ℂ)) :
      LinearMap.toMatrix' (linHom (mulVecRepresentation U) (mulVecRepresentation U') g M) =
        U' g * LinearMap.toMatrix' M * U g⁻¹ := by
    rw [linHom_apply, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← Matrix.mul_assoc]
    exact congrArg₂ (· * _ * ·) (Matrix.toMatrix'_mulVecLin (U' g))
      (Matrix.toMatrix'_mulVecLin (U g⁻¹))
  have hinv (M : (m → ℂ) →ₗ[ℂ] (n → ℂ)) :
      M ∈ (linHom (mulVecRepresentation U) (mulVecRepresentation U')).invariants ↔
        LinearMap.toMatrix' M ∈ intertwiningMatrices U' U := by
    refine forall_congr' fun g ↦ ?_
    rw [← LinearMap.toMatrix'.injective.eq_iff, hconj]
    constructor
    · intro h
      conv_rhs => rw [← h]
      rw [Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
    · intro h
      rw [h, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    have hmem (x : X) : A x ∈ intertwiningMatrices U U' := fun g ↦ by
      refine Matrix.ext_iff_trace_mul_right.mpr fun N ↦ ?_
      have h := congrFun (LinearMap.congr_fun (h1 g⁻¹) (U' g * N).mulVecLin) x
      rw [LinearMap.comp_apply, rectangularSiteMap_apply, rectangularSiteMap_apply, hconj,
        Matrix.toMatrix'_mulVecLin, inv_inv, ← Matrix.mul_assoc (U' g⁻¹), ← map_mul,
        inv_mul_cancel, map_one, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
      exact h
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)) fun M hM ↦ ?_
    by_contra hMs
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hMs
    obtain ⟨N, hN⟩ : ∃ N : Matrix n m ℂ, ∀ K, f K = (K * N).trace := by
      refine ⟨Matrix.of fun j i ↦ f (Matrix.single i j 1), fun K ↦ ?_⟩
      conv_lhs => rw [Matrix.matrix_eq_sum_single K]
      simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    have h0 := h2 (twirl U' U N).mulVecLin ((hinv _).mpr (by
      rw [Matrix.toMatrix'_mulVecLin]
      exact twirl_mem _ _ _)) (funext fun x ↦ by
        rw [rectangularSiteMap_apply, Matrix.toMatrix'_mulVecLin, Matrix.trace_mul_comm,
          trace_twirl_mul (hmem x), Matrix.trace_mul_comm, ← hN]
        exact hle (Submodule.subset_span ⟨x, rfl⟩))
    refine hf ?_
    rw [hN, Matrix.trace_mul_comm, ← trace_twirl_mul hM,
      ← Matrix.toMatrix'_mulVecLin (twirl U' U N), h0, map_zero, Matrix.zero_mul, Matrix.trace_zero]
  · intro h
    have hmem (x : X) : A x ∈ intertwiningMatrices U U' := h ▸ Submodule.subset_span ⟨x, rfl⟩
    refine ⟨fun g ↦ LinearMap.ext fun M ↦ funext fun x ↦ ?_, fun M hM h0 ↦ ?_⟩
    · rw [LinearMap.comp_apply, rectangularSiteMap_apply, rectangularSiteMap_apply, hconj,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hmem x g, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    · refine LinearMap.toMatrix'.injective ((eq_of_trace_mul_eq_of_mem_intertwiningMatrices
        ((hinv M).mp hM) (zero_mem _) fun N hN ↦ ?_).trans (map_zero _).symm)
      rw [← h] at hN
      rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_mul_comm]
      induction hN using Submodule.span_induction with
      | mem N hN =>
        obtain ⟨x, rfl⟩ := hN
        exact congrFun h0 x
      | zero => rw [Matrix.zero_mul, Matrix.trace_zero]
      | add N N' _ _ h h' => rw [Matrix.add_mul, Matrix.trace_add, h, h', add_zero]
      | smul c N _ h => rw [Matrix.smul_mul, Matrix.trace_smul, h, smul_zero]

end SiteMap

variable {N : ℕ} [NeZero N] {D : Fin N → ℕ} {X : Fin N → Type*} {G : Type*} [Group G] [Finite G]
  {U : ∀ k, G →* Matrix (Fin (D k)) (Fin (D k)) ℂ}
  {A : ∀ k, X k → Matrix (Fin (D k)) (Fin (D (k + 1))) ℂ}

/-- **Parent Hamiltonians of `G`-injective chains with a different representation on each bond.**
On a ring of `N` sites let the tensor at site `k` be `G`-injective for the representations `U k`
and `U (k + 1)` on its two bonds, and let the same irreducible representations occur on all bonds.
For every range `2 ≤ L ≤ N`, let each term of the Hamiltonian be a positive operator on `L`
consecutive sites whose kernel is the ground space of that window. Then the kernel of the
Hamiltonian is spanned by the matrix product vectors with the closures `U_g`, and its dimension is
the number of irreducible representations that occur on a bond.

Source: arXiv:1001.3807, Theorems 4.11 and 4.12 (lines 1177–1238), with the remark in
lines 919–921. -/
theorem ker_hamiltonian_eq_span_ringClosure_of_isGInjective [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] [∀ k, Nonempty (X k)]
    (hA : ∀ k, IsGInjective
      (linHom (mulVecRepresentation (U k)) (mulVecRepresentation (U (k + 1))))
      (rectangularSiteMap (A k)))
    (hU : ∀ a b, irreducibleCharacters (mulVecRepresentation (U a)) =
      irreducibleCharacters (mulVecRepresentation (U b))) {L : ℕ} (hL : 2 ≤ L) (hLN : L ≤ N)
    (h : ∀ c, Matrix (ManyBody.RegionConfig X (ringWindow (· + 1) L c))
      (ManyBody.RegionConfig X (ringWindow (· + 1) L c)) ℂ)
    (hpos : ∀ c, (h c).PosSemidef)
    (hker : ∀ c, (h c).mulVecLin.ker = ringWindowGroundSpace (s := (· + 1)) A L c) :
    (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        Submodule.span ℂ (Set.range fun g ↦
          ringClosure (s := (· + 1)) A 0 (siteAfter_ring 0) (U 0 g)) ∧
      Module.finrank ℂ
          (ManyBody.Interaction.ofPlace (ringWindow (· + 1) L) h).hamiltonian.mulVecLin.ker =
        (irreducibleCharacters (mulVecRepresentation (U 0))).ncard := by
  classical
  have hspan (k) := (isGInjective_rectangularSiteMap_iff _ _ _).mp (hA k)
  refine ker_hamiltonian_ringWindow_eq_span_ringClosure
    (fun k x ↦ hspan k ▸ Submodule.subset_span ⟨x, rfl⟩) hU one_pos (fun c ↦ ?_) hL hLN h hpos hker
  refine Eq.trans ?_ (hspan c)
  congr 1
  ext M
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ c, (Matrix.mul_one _).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Function.update (fun k ↦ Classical.arbitrary (X k)) c x, (Matrix.mul_one _).trans ?_⟩
    rw [Function.update_self]

end MPSTensor
