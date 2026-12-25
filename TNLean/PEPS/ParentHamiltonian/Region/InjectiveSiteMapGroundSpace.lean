/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Dynamics.InteractionOperations
public import QICLean.ManyBody.Hamiltonian.FrustrationFree
public import QICLean.ManyBody.Sites.CutMatrix
import QICLean.Algebra.Kronecker.PiKroneckerRange

/-!
# Injective images of unique ground states

Let the terms `h i ≥ 0` act on regions `R i` that cover the sites, and apply an injective map `P v`
at every site. If the terms `k i ≥ 0` have the images of the kernels of the `h i` as kernels, the
ground space of `∑ k i` is the image of the ground space of `∑ h i`. Hence a state obtained by
injective site maps from the unique ground state of a frustration-free Hamiltonian is the unique
ground state of a Hamiltonian on the same regions.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 2100 (Section IV.C)]
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexOrder Kronecker

namespace TNLean.PEPS

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]

omit [∀ v, DecidableEq (X v)] [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)] in
private lemma cutMatrix_piKronecker_mulVec (P : (v : V) → Matrix (Y v) (X v) ℂ) (D : Finset V)
    (ψ : Config X → ℂ) :
    cutMatrix D (piKronecker P *ᵥ ψ) =
      piKronecker (fun w : {v // v ∈ D} ↦ P w.val) * cutMatrix D ψ *
        (piKronecker fun w : {v // v ∉ D} ↦ P w.val)ᵀ := by
  exact cutMatrix_mulVec_of_cutOperator_eq_kronecker (reindex_cutEquiv_piKronecker P) ψ

private lemma col_mul_mem {l m n : Type*} [Fintype m] {G : Submodule ℂ (l → ℂ)} {N : Matrix l m ℂ}
    (hN : ∀ t, N.col t ∈ G) (B : Matrix m n ℂ) (t : n) : (N * B).col t ∈ G := by
  have h1 : (N * B).col t = ∑ s, B s t • N.col s := by
    ext x
    simp [Matrix.mul_apply, mul_comm]
  rw [h1]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hN s)

omit [∀ v, DecidableEq (X v)] in
/-- **Local ground spaces under injective site maps.** Let the regions `R i` cover the sites, let
`G i` be a space of vectors on `R i`, and let the kernel of `k i ≥ 0` be the image of `G i` under
the injective maps `P v`. The zero-energy vectors of `∑ k i` are the images of the vectors `φ` all
of whose slices on every `R i` lie in `G i`. Source: CPGSV21, line 2100. -/
theorem hamiltonian_ofPlace_mulVec_eq_zero_iff_exists_piKronecker {ι : Type*} [Fintype ι]
    (R : ι → Finset V) (hR : ∀ v, ∃ i, v ∈ R i) (P : (v : V) → Matrix (Y v) (X v) ℂ)
    (hP : ∀ v, Function.Injective (P v).mulVec)
    (G : (i : ι) → Submodule ℂ (RegionConfig X (R i) → ℂ))
    (k : (i : ι) → Matrix (RegionConfig Y (R i)) (RegionConfig Y (R i)) ℂ)
    (hk : ∀ i, (k i).PosSemidef)
    (hker : ∀ i, (k i).mulVecLin.ker =
      (G i).map (piKronecker fun w : {v // v ∈ R i} ↦ P w.val).mulVecLin) (ψ : Config Y → ℂ) :
    (Interaction.ofPlace R k).hamiltonian *ᵥ ψ = 0 ↔
      ∃ φ : Config X → ℂ, (∀ i τ, (cutMatrix (R i) φ).col τ ∈ G i) ∧ piKronecker P *ᵥ φ = ψ := by
  classical
  have hz : (Interaction.ofPlace R k).hamiltonian *ᵥ ψ = 0 ↔ ∀ i, k i * cutMatrix (R i) ψ = 0 := by
    rw [Interaction.hamiltonian_mulVec_eq_zero_iff fun i ↦ posSemidef_place (hk i)]
    exact forall_congr' fun i ↦ by
      rw [← cutMatrix_place_mulVec, cutMatrix_eq_zero_iff, Interaction.ofPlace_term]
  -- a matrix is killed by `k i` if and only if it is the image of one with columns in `G i`
  have hmat (i) {κ : Type _} (M : Matrix (RegionConfig Y (R i)) κ ℂ) : k i * M = 0 ↔
      ∃ N : Matrix (RegionConfig X (R i)) κ ℂ, (∀ t, N.col t ∈ G i) ∧
        piKronecker (fun w : {v // v ∈ R i} ↦ P w.val) * N = M := by
    constructor
    · intro hM
      have h1 (t : κ) : ∃ x ∈ G i,
          piKronecker (fun w : {v // v ∈ R i} ↦ P w.val) *ᵥ x = M.col t := by
        have h2 : M.col t ∈ (k i).mulVecLin.ker := funext fun s ↦ congrFun (congrFun hM s) t
        rw [hker] at h2
        exact h2
      choose x hx hxM using h1
      exact ⟨of fun s t ↦ x t s, hx, ext fun s t ↦ congrFun (hxM t) s⟩
    · rintro ⟨N, hN, rfl⟩
      ext s t
      have h2 : piKronecker (fun w : {v // v ∈ R i} ↦ P w.val) *ᵥ N.col t ∈
          (k i).mulVecLin.ker := by
        rw [hker]
        exact ⟨N.col t, hN t, rfl⟩
      exact congrFun h2 s
  rw [hz]
  constructor
  · intro hψ
    have hL' (v) : ∃ L : Matrix (X v) (Y v) ℂ, L * P v = 1 := by
      obtain ⟨g, hg⟩ := (P v).mulVecLin.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr (hP v))
      refine ⟨LinearMap.toMatrix' g, ?_⟩
      rw [← Matrix.toMatrix'_mulVecLin (P v), ← LinearMap.toMatrix'_comp, hg,
        LinearMap.toMatrix'_id]
    choose L hL using hL'
    choose N hN hNψ using fun i ↦ (hmat i _).mp (hψ i)
    have hfix : piKronecker (fun v ↦ P v * L v) *ᵥ ψ = ψ := by
      refine piKronecker_mulVec_eq_self_of_slice _ _ fun v τ ↦ ?_
      obtain ⟨i, hi⟩ := hR v
      obtain ⟨y, hy⟩ := piKronecker_mulVec_slice_mem_range
        (fun w : {v // v ∈ R i} ↦ P w.val) ((N i).col fun w ↦ τ w.val) ⟨v, hi⟩ fun w ↦ τ w.val
      have h2 : (fun s ↦ ψ (Function.update τ v s)) = P v *ᵥ y := by
        rw [← mulVecLin_apply, hy]
        funext s
        have h3 := congrFun (congrFun (hNψ i) (Function.update (fun w ↦ τ w.val) ⟨v, hi⟩ s))
          fun w ↦ τ w.val
        refine Eq.trans ?_ h3.symm
        rw [cutMatrix_apply]
        congr 1
        funext w
        by_cases hw : w ∈ R i
        · rw [cutEquiv_symm_apply_mem _ _ hw]
          by_cases hwv : w = v
          · subst hwv
            simp
          · rw [Function.update_of_ne hwv, Function.update_of_ne
              fun h ↦ hwv (congrArg Subtype.val h)]
        · rw [cutEquiv_symm_apply_not_mem _ _ hw, Function.update_of_ne]
          rintro rfl
          exact hw hi
      rw [h2, mulVec_mulVec, Matrix.mul_assoc, hL, Matrix.mul_one]
    refine ⟨piKronecker L *ᵥ ψ, fun i ↦ ?_, by rw [mulVec_mulVec, piKronecker_mul, hfix]⟩
    rw [cutMatrix_piKronecker_mulVec, ← hNψ, ← Matrix.mul_assoc (piKronecker _), piKronecker_mul]
    simp only [hL, piKronecker_one, Matrix.one_mul]
    exact col_mul_mem (hN i) _
  · rintro ⟨φ, hφ, rfl⟩ i
    rw [cutMatrix_piKronecker_mulVec, Matrix.mul_assoc]
    exact (hmat i _).mpr ⟨_, col_mul_mem (hφ i) _, rfl⟩

/-- **Ground spaces under site maps with left inverses.** Let `h i ≥ 0` be terms on regions `R i`
that cover the sites, and let `k i ≥ 0` be terms on the same regions for the system with the sites
`Y v`, whose kernels are the images of the kernels of the `h i` under the maps `P v`. If every
`P v` is injective, the ground space of `∑ k i` is the image of the ground space of `∑ h i` under
the product of the `P v`. Source: CPGSV21, line 2100. -/
theorem ker_hamiltonian_ofPlace_eq_map_piKronecker {ι : Type*} [Fintype ι] (R : ι → Finset V)
    (hR : ∀ v, ∃ i, v ∈ R i) (P : (v : V) → Matrix (Y v) (X v) ℂ)
    (hP : ∀ v, Function.Injective (P v).mulVec)
    (h : (i : ι) → Matrix (RegionConfig X (R i)) (RegionConfig X (R i)) ℂ)
    (hh : ∀ i, (h i).PosSemidef)
    (k : (i : ι) → Matrix (RegionConfig Y (R i)) (RegionConfig Y (R i)) ℂ)
    (hk : ∀ i, (k i).PosSemidef)
    (hker : ∀ i, (k i).mulVecLin.ker =
      (h i).mulVecLin.ker.map (piKronecker fun w : {v // v ∈ R i} ↦ P w.val).mulVecLin) :
    (Interaction.ofPlace R k).hamiltonian.mulVecLin.ker =
      (Interaction.ofPlace R h).hamiltonian.mulVecLin.ker.map (piKronecker P).mulVecLin := by
  ext ψ
  rw [LinearMap.mem_ker, mulVecLin_apply, hamiltonian_ofPlace_mulVec_eq_zero_iff_exists_piKronecker
    R hR P hP _ k hk hker, Submodule.mem_map]
  refine exists_congr fun φ ↦ and_congr_left fun _ ↦ ?_
  rw [LinearMap.mem_ker, mulVecLin_apply,
    Interaction.hamiltonian_mulVec_eq_zero_iff fun i ↦ posSemidef_place (hh i)]
  refine forall_congr' fun i ↦ ?_
  rw [Interaction.ofPlace_term, ← cutMatrix_eq_zero_iff (D := R i), cutMatrix_place_mulVec]
  exact ⟨fun h1 ↦ ext fun s τ ↦ congrFun (h1 τ) s, fun h1 τ ↦ funext fun s ↦
    congrFun (congrFun h1 s) τ⟩

/-- **Injective images of unique ground states.** If `Ω` spans the ground space of the `h i ≥ 0`,
its image under injective site maps spans the ground space of the `k i ≥ 0` whose kernels are the
images of those of the `h i`. Source: CPGSV21, line 2100. -/
theorem ker_hamiltonian_ofPlace_eq_span_piKronecker {ι : Type*} [Fintype ι] (R : ι → Finset V)
    (hR : ∀ v, ∃ i, v ∈ R i) (P : (v : V) → Matrix (Y v) (X v) ℂ)
    (hP : ∀ v, Function.Injective (P v).mulVec)
    (h : (i : ι) → Matrix (RegionConfig X (R i)) (RegionConfig X (R i)) ℂ)
    (hh : ∀ i, (h i).PosSemidef)
    (k : (i : ι) → Matrix (RegionConfig Y (R i)) (RegionConfig Y (R i)) ℂ)
    (hk : ∀ i, (k i).PosSemidef)
    (hker : ∀ i, (k i).mulVecLin.ker =
      (h i).mulVecLin.ker.map (piKronecker fun w : {v // v ∈ R i} ↦ P w.val).mulVecLin)
    {Ω : Config X → ℂ}
    (hΩ : (Interaction.ofPlace R h).hamiltonian.mulVecLin.ker = Submodule.span ℂ {Ω}) :
    (Interaction.ofPlace R k).hamiltonian.mulVecLin.ker =
      Submodule.span ℂ {piKronecker P *ᵥ Ω} := by
  rw [ker_hamiltonian_ofPlace_eq_map_piKronecker R hR P hP h hh k hk hker, hΩ,
    Submodule.map_span, Set.image_singleton, mulVecLin_apply]

end TNLean.PEPS
