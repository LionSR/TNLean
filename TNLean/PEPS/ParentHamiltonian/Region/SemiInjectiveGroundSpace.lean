/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Region.InjectiveSiteMapGroundSpace

/-!
# The unique ground state of a semi-injective PEPS

A semi-injective PEPS is a product of entangled states `φ q` of plaquettes, followed by an
injective map at every site. The site `v` holds the pieces `e` with `s e = v`, and the piece `e`
belongs to the plaquette `p e`. The state is the unique ground state of a frustration-free
Hamiltonian with one term for each plaquette, on the sites of that plaquette.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, line 2100 (Section IV.C)]
-/

@[expose] public section

open ManyBody Matrix
open scoped ComplexOrder

namespace TNLean.PEPS

variable {V E Q : Type*} {Z : E → Type*}

/-- The configurations of the pieces at the site `v`. -/
abbrev SitePieces (Z : E → Type*) (s : E → V) (v : V) : Type _ :=
  (e : {e // s e = v}) → Z e

/-- The product `⨂ φ q` of the states of the plaquettes, as a state of the sites. -/
def plaquetteProduct [Fintype Q] (s : E → V) (p : E → Q)
    (φ : (q : Q) → ((e : {e // p e = q}) → Z e) → ℂ) (x : Config (SitePieces Z s)) : ℂ :=
  ∏ q, φ q fun e ↦ x (s e) ⟨e, rfl⟩

/-- The sites of the plaquette `q`. -/
def plaquetteSites [Fintype E] [DecidableEq V] [DecidableEq Q] (s : E → V) (p : E → Q) (q : Q) :
    Finset V :=
  Finset.image s {e | p e = q}

variable [Fintype E] [DecidableEq V] [DecidableEq Q] {s : E → V} {p : E → Q}

lemma mem_plaquetteSites {e : E} {q : Q} (h : p e = q) : s e ∈ plaquetteSites s p q :=
  Finset.mem_image_of_mem s (by simp [h])

/-- The vectors on the sites of the plaquette `q` that are the product of `φ q` with a vector of the
pieces that belong to other plaquettes. -/
def plaquetteSpace (s : E → V) (p : E → Q) (φ : (q : Q) → ((e : {e // p e = q}) → Z e) → ℂ)
    (q : Q) :
    Submodule ℂ (RegionConfig (SitePieces Z s) (plaquetteSites s p q) → ℂ) where
  carrier := {χ | ∃ g : ((e : {e // s e ∈ plaquetteSites s p q ∧ p e ≠ q}) → Z e) → ℂ, ∀ x,
    χ x = φ q (fun e ↦ x ⟨s e, mem_plaquetteSites e.property⟩ ⟨e, rfl⟩) *
      g fun e ↦ x ⟨s e, e.property.1⟩ ⟨e, rfl⟩}
  add_mem' := by
    rintro _ _ ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', fun x ↦ by simp [hg, hg', mul_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨g, hg⟩
    exact ⟨c • g, fun x ↦ by simp [hg, mul_left_comm]⟩

variable [Fintype Q]

/-- The slices of the product state on the sites of a plaquette are products with its state. -/
private lemma col_plaquetteProduct_mem (φ : (q : Q) → ((e : {e // p e = q}) → Z e) → ℂ) (q : Q)
    (x₀ : (e : E) → Z e) (τ) :
    (cutMatrix (X := SitePieces Z s) (plaquetteSites s p q) (plaquetteProduct s p φ)).col τ ∈
      plaquetteSpace s p φ q := by
  refine ⟨fun w ↦ ∏ q' ∈ Finset.univ.erase q, φ q' fun e ↦
    if h : s e ∈ plaquetteSites s p q then
      if h' : p e = q then x₀ e else w ⟨e, h, h'⟩ else τ ⟨s e, h⟩ ⟨e, rfl⟩, fun x ↦ ?_⟩
  rw [col_apply, cutMatrix_apply, plaquetteProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
  congr 1
  · refine congrArg _ (funext fun e ↦ ?_)
    rw [cutEquiv_symm_apply_mem]
  · refine Finset.prod_congr rfl fun q' hq' ↦ congrArg _ (funext fun e ↦ ?_)
    split_ifs with h h'
    · exact absurd (e.property.symm.trans h') (Finset.ne_of_mem_erase hq')
    · rw [cutEquiv_symm_apply_mem _ _ h]
    · rw [cutEquiv_symm_apply_not_mem _ _ h]

/-- A vector whose slices on every plaquette are products with the state of the plaquette is a
multiple of the product state. -/
private lemma exists_eq_smul_plaquetteProduct [Finite V]
    {φ : (q : Q) → ((e : {e // p e = q}) → Z e) → ℂ} (hφ : ∀ q, φ q ≠ 0)
    {ψ : Config (SitePieces Z s) → ℂ}
    (hψ : ∀ q τ, (cutMatrix (plaquetteSites s p q) ψ).col τ ∈ plaquetteSpace s p φ q) :
    ∃ c : ℂ, c • plaquetteProduct s p φ = ψ := by
  classical
  have hstep (q) (x y : (e : E) → Z e) (hxy : ∀ e, p e ≠ q → x e = y e) :
      φ q (fun e ↦ y e) * ψ (fun _ e ↦ x e) = φ q (fun e ↦ x e) * ψ fun _ e ↦ y e := by
    let D := plaquetteSites s p q
    obtain ⟨g, hg⟩ := hψ q fun v e ↦ x e
    have h1 (z : (e : E) → Z e) (hz : ∀ e, p e ≠ q → x e = z e) :
        ψ (fun _ e ↦ z e) = φ q (fun e ↦ z e) * g fun e ↦ x e := by
      have h2 := hg fun v e ↦ z e
      rw [col_apply, cutMatrix_apply] at h2
      refine Eq.trans (congrArg ψ ?_) (h2.trans (congrArg _ (congrArg g (funext fun e ↦
        (hz _ e.property.2).symm))))
      funext v e
      by_cases hv : v ∈ D
      · rw [cutEquiv_symm_apply_mem _ _ hv]
      · rw [cutEquiv_symm_apply_not_mem _ _ hv]
        refine (hz _ fun h ↦ hv ?_).symm
        rw [← e.property]
        exact mem_plaquetteSites h
    rw [h1 x fun _ _ ↦ rfl, h1 y hxy]
    ring
  choose z₀ hz₀ using fun q ↦ Function.ne_iff.mp (hφ q)
  let z : (e : E) → Z e := fun e ↦ z₀ (p e) ⟨e, rfl⟩
  have hz (q) : φ q (fun e ↦ z e) ≠ 0 := by
    convert hz₀ q using 2
    funext ⟨e, he⟩
    subst he
    rfl
  have hind (x : (e : E) → Z e) (T : Finset Q) :
      (∏ q ∈ T, φ q fun e ↦ z e) * ψ (fun _ e ↦ x e) =
        (∏ q ∈ T, φ q fun e ↦ x e) * ψ fun _ e ↦ if p e ∈ T then z e else x e := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert q T hq ih =>
      have h1 := hstep q (fun e ↦ if p e ∈ T then z e else x e)
        (fun e ↦ if p e ∈ insert q T then z e else x e) fun e he ↦ by simp [he]
      have h2 : (fun e : {e // p e = q} ↦ if p e ∈ insert q T then z e else x e) =
          fun e : {e // p e = q} ↦ z e := by
        funext e; simp [e.property]
      have h3 : (fun e : {e // p e = q} ↦ if p e ∈ T then z e else x e) =
          fun e : {e // p e = q} ↦ x e := by
        funext e; simp [e.property, hq]
      rw [h2, h3] at h1
      rw [Finset.prod_insert hq, Finset.prod_insert hq, mul_assoc, ih, mul_left_comm, h1]
      ring
  have hprod : ∏ q, φ q (fun e ↦ z e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hz q
  refine ⟨ψ (fun _ e ↦ z e) / ∏ q, φ q fun e ↦ z e, funext fun x ↦ ?_⟩
  have hx : x = fun v (e : {e // s e = v}) ↦ x (s e) ⟨e, rfl⟩ := by
    funext v ⟨e, he⟩
    subst he
    rfl
  have h1 := hind (fun e ↦ x (s e) ⟨e, rfl⟩) Finset.univ
  simp only [Finset.mem_univ, ite_true, ← hx] at h1
  rw [Pi.smul_apply, smul_eq_mul, plaquetteProduct, div_mul_eq_mul_div, div_eq_iff hprod,
    mul_comm, ← h1, mul_comm]

/-- **A semi-injective PEPS is a unique ground state.** Let nonzero states `φ q` of the plaquettes
be given, let every site hold at least one piece, and let `P v` be injective maps at the sites. If
the term `k q ≥ 0` on the sites of the plaquette `q` has as kernel the image of the vectors that
contain the factor `φ q`, the ground space of `∑ k q` is spanned by the image of `⨂ φ q` under the
maps `P v`. Source: CPGSV21, line 2100. -/
theorem ker_hamiltonian_ofPlace_plaquetteProduct_eq_span [Fintype V] [∀ e, Fintype (Z e)]
    [DecidableEq E] {Y : V → Type*} [∀ v, Fintype (Y v)]
    [∀ v, DecidableEq (Y v)] (hs : Function.Surjective s)
    {φ : (q : Q) → ((e : {e // p e = q}) → Z e) → ℂ} (hφ : ∀ q, φ q ≠ 0)
    (P : (v : V) → Matrix (Y v) (SitePieces Z s v) ℂ)
    (hP : ∀ v, Function.Injective (P v).mulVec)
    (k : (q : Q) → Matrix (RegionConfig Y (plaquetteSites s p q))
      (RegionConfig Y (plaquetteSites s p q)) ℂ)
    (hk : ∀ q, (k q).PosSemidef)
    (hker : ∀ q, (k q).mulVecLin.ker = (plaquetteSpace s p φ q).map
      (piKronecker fun w : {v // v ∈ plaquetteSites s p q} ↦ P w.val).mulVecLin) :
    (Interaction.ofPlace (plaquetteSites s p) k).hamiltonian.mulVecLin.ker =
      Submodule.span ℂ {piKronecker P *ᵥ plaquetteProduct s p φ} := by
  classical
  ext ψ
  rw [LinearMap.mem_ker, mulVecLin_apply, hamiltonian_ofPlace_mulVec_eq_zero_iff_exists_piKronecker
    _ (fun v ↦ ?_) P hP _ k hk hker, Submodule.mem_span_singleton]
  · constructor
    · rintro ⟨χ, hχ, rfl⟩
      obtain ⟨c, rfl⟩ := exists_eq_smul_plaquetteProduct hφ hχ
      exact ⟨c, (mulVec_smul _ _ _).symm⟩
    · rintro ⟨c, rfl⟩
      choose z₀ hz₀ using fun q ↦ Function.ne_iff.mp (hφ q)
      let z : (e : E) → Z e := fun e ↦ z₀ (p e) ⟨e, rfl⟩
      exact ⟨c • plaquetteProduct s p φ, fun q τ ↦
        Submodule.smul_mem _ c (col_plaquetteProduct_mem φ q z τ), mulVec_smul _ _ _⟩
  · obtain ⟨e, rfl⟩ := hs v
    exact ⟨p e, mem_plaquetteSites rfl⟩

end TNLean.PEPS
