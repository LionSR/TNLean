/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoUnitary
public import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledPlaquetteParent
import TNLean.PEPS.ParentHamiltonian.Reblocking.MultiplicityRegularTwoByTwoGeometries
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoNonzero
import QICLean.Algebra.Kronecker.PiKroneckerRange
import TNLean.PEPS.Injectivity.Regular.TwoByTwoTensorIsometry
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Site-dependent depth-1 ambient unitary renormalization for `2 × 2` regular PEPS

For any finite group `G`, finite physical alphabet `P`, and site-dependent regular `G`-isometric
tensors `a`, `b`: (1) local block Gram equalization intertwines `twoByTwoBlockMatrixHet a` with
`√(|G| · (∏ i, c i) / d)` times `twoByTwoEmbeddedSurplusMatrix b ι`; (2) `Uren = ⨂_v Uloc(v)`
renormalizes closed twisted tori (`w, h ≥ 1`, scale `(∏_p √(c p)) · (∏_v √(d v))⁻¹ · (√|G|)^{3wh}`),
open rectangles (`Im Ψ_f^{open} → Im Ψ_c^{open} ⊗ L_anc^{open}`), and twisted cylinders
(`Im Ψ_f^{cyl}(g) → Im Ψ_c^{cyl}(g) ⊗ L_anc^{cyl}`,
`dim Im(Ψ_c^{cyl}(b, g)) · |Z_G(g)| = |G|^{2w}`); (3) setting `b v = a₀` conjugates the
commuting-closure subspace onto `(ker H_c(a₀)) ⊗ ℂ Ω_anc` (`w, h ≥ 2`) with
`M Π_f M† = Π_c(a₀) ⊗ |Ω_anc⟩⟨Ω_anc|`.

Source: SCP10, arXiv:1001.3807, Def. 5.6, Thms. 5.7, 5.9, 6.9, Obs. 6.5–6.6
(`Papers/1001.3807/paper_v3.tex`, lines 1515–1621, 1818–1915, 2027–2076).
The tensors here are regular `G`-isometric (`w, h ≥ 1`, ground sector `w, h ≥ 2`); other
representations are treated in the `MultiplicityRegular` and `SemiRegular` modules here. See
`docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace TNLean.PEPS
local notation "RegIso " t:arg => IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap t)
private abbrev RegGram {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]
    (a : (Fin 4 → G) → P → ℂ) (c : ℝ) : Prop :=
  ∀ η θ, (∑ s : P, star (a η s) * a θ s) =
    ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0
private theorem prod_sqrt_div_ne_zero {I : Type*} [Fintype I] {c : I → ℝ} {c₀ : ℝ}
    (hc : ∀ i, 0 < c i) (hc₀ : 0 < c₀) : ((∏ i : I, Real.sqrt (c i / c₀) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (div_pos (hc i) hc₀)).ne'
private theorem unitary_conjTranspose_pair {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hU : M ∈ Matrix.unitaryGroup α ℂ) : Mᴴ * M = 1 ∧ M * Mᴴ = 1 :=
  ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU,
   by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU⟩
private theorem map_span_range_eq_of_smul {ι α β : Type*} [AddCommMonoid α] [Module ℂ α]
    [AddCommMonoid β] [Module ℂ β] (f : α →ₗ[ℂ] β) {u : ι → α} {v : ι → β} {r : ℂ} (hr : r ≠ 0)
    (h : ∀ i, f (u i) = r • v i) :
    Submodule.map f (Submodule.span ℂ (Set.range u)) = Submodule.span ℂ (Set.range v) := by
  rw [Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      change f (u i) ∈ _; rw [h i]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      have h' := congrArg (r⁻¹ • ·) (h i); rw [smul_smul, inv_mul_cancel₀ hr, one_smul] at h'
      rw [← h']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-! ### Heterogeneous local `2 × 2` block Gram equalization -/
section HeterogeneousLocalBlockUnitary
variable {G P : Type*} [Group G] [Fintype G] [Fintype P]
local notation "M4" => Matrix (Fin 4 → P) (Fin 4 → P) ℂ
local notation "MP" => Matrix P P ℂ
local notation "UG4" => Matrix.unitaryGroup (Fin 4 → P) ℂ
local notation "UGP" => Matrix.unitaryGroup P ℂ

/-- Literal `2 × 2` blocked tensor matrix for four site-dependent tensors `a`. SCP10, Obs. 6.6. -/
def twoByTwoBlockMatrixHet (a : Fin 4 → (Fin 4 → G) → P → ℂ) :
    Matrix (Fin 4 → P) (Fin 4 → G × G) ℂ := Matrix.of fun σ α ↦ twoByTwoTensor a α σ

/-- Original tensor `b` on site `0` with surplus labels embedded via `ι` in `1..3`. SCP10, 6.6. -/
def twoByTwoEmbeddedSurplusMatrix [DecidableEq P]
    (b : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Matrix (Fin 4 → P) (Fin 4 → G × G) ℂ :=
  Matrix.of fun σ α ↦ b (fun i ↦ (α i).1) (σ 0) *
    if (fun i : Fin 3 ↦ σ i.succ) = ι (fun i ↦ (α i).1⁻¹ * (α i).2) then 1 else 0

/-- Gram matrix of `twoByTwoBlockMatrixHet a` from four local Gram identities. SCP10, 6.2, 6.6. -/
theorem twoByTwoBlockMatrixHet_conjTranspose_mul [DecidableEq G]
    (a : Fin 4 → (Fin 4 → G) → P → ℂ) (c : Fin 4 → ℝ)
    (hlocal : ∀ i η θ, (∑ s : P, star (a i η s) * a i θ s) =
      ((c i : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0) :
    (twoByTwoBlockMatrixHet a)ᴴ * twoByTwoBlockMatrixHet a = Matrix.of fun α β ↦
      (∏ i : Fin 4, (c i : ℂ)) * ∑ g : G, if α = g • β then 1 else 0 := by
  classical
  ext α β; change (∑ σ, star (twoByTwoTensor a α σ) * twoByTwoTensor a β σ) = _
  rw [twoByTwoTensor_gram_expansion]
  simp_rw [hlocal, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, Fintype.prod_boole, ← Finset.mul_sum]
  calc _ = ((∏ i : Fin 4, (c i : ℂ)) / (Fintype.card G : ℂ) ^ 4) *
          ((Fintype.card G : ℂ) ^ 4 * ∑ g : G, if α = g • β then (1 : ℂ) else 0) := by
        congr 1; convert sum_twoByTwoSiteLegs_compatible α β using 4; split_ifs <;> rfl
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _
          (pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))))]; rfl

/-- Gram matrix of `twoByTwoEmbeddedSurplusMatrix b ι` for target `b` with constant `d`. SCP10. -/
theorem twoByTwoEmbeddedSurplusMatrix_conjTranspose_mul [DecidableEq G] [DecidableEq P]
    (b : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (d : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G, (∑ s : P, star (b η s) * b θ s) =
      ((d : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0) :
    (twoByTwoEmbeddedSurplusMatrix b ι)ᴴ * twoByTwoEmbeddedSurplusMatrix b ι =
      Matrix.of fun α β ↦ ((d : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if α = g • β then 1 else 0 := by
  have h1 : ∀ η θ : Fin 4 → G × Fin 1, (∑ s : P, star (multRegOneSite b η s) *
      multRegOneSite b θ s) = ((d : ℂ) / (Fintype.card G : ℂ)) *
        ∑ g : G, if η = (fun i ↦ multRegAct g (θ i)) then 1 else 0 := fun η θ ↦ by
    dsimp only [multRegOneSite]
    rw [hlocal (fun i ↦ (η i).1) (fun i ↦ (θ i).1)]; congr 1
    refine Finset.sum_congr rfl fun g _ ↦ if_congr ?_ rfl rfl
    simp [funext_iff, Prod.ext_iff, multRegAct, eq_iff_true_of_subsingleton]
  have hG := multRegTwoByTwoEmbeddedSurplusMatrix_gram (multRegOneSite b) (multRegOneEmb ι) d h1
  ext α β
  have hentry := congrFun (congrFun hG (fun i ↦ (((α i).1, 0), ((α i).2, 0))))
    (fun i ↦ (((β i).1, 0), ((β i).2, 0)))
  have hι (γ : Fin 4 → G) : multRegOneEmb ι (fun i ↦ (γ i, 0)) = ι γ := rfl
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    twoByTwoEmbeddedSurplusMatrix, multRegTwoByTwoEmbeddedSurplusMatrix, multRegOneSite,
    hι, multRegPairAct, multRegAct, funext_iff,
    Prod.ext_iff, Pi.smul_apply, Prod.smul_def, smul_eq_mul, and_true] using hentry

private theorem smul_sqrt_conjTranspose_mul {m n : Type*} [Fintype m] {x : ℝ} (hx : 0 ≤ x)
    (M : Matrix m n ℂ) :
    ((Real.sqrt x : ℂ) • M)ᴴ * ((Real.sqrt x : ℂ) • M) = (x : ℂ) • (Mᴴ * M) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- **Heterogeneous local `2 × 2` block unitary (fixed Gram constants):** intertwines
`twoByTwoBlockMatrixHet a` with `√(|G| · (∏ i, c i) / d)` times
`twoByTwoEmbeddedSurplusMatrix b ι`. Source: SCP10, Obs. 6.6. -/
theorem exists_localTwoByTwoAmbientUnitary_het_of_gram [DecidableEq G] [DecidableEq P]
    (a : Fin 4 → (Fin 4 → G) → P → ℂ) (c : Fin 4 → ℝ) (hc : ∀ i, 0 < c i)
    (ha : ∀ i η θ, (∑ s : P, star (a i η s) * a i θ s) =
      ((c i : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0)
    (b : (Fin 4 → G) → P → ℂ) (d : ℝ) (hd : 0 < d)
    (hb : ∀ η θ, (∑ s : P, star (b η s) * b θ s) =
      ((d : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0)
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    let s := Real.sqrt ((Fintype.card G : ℝ) * (∏ i : Fin 4, c i) / d)
    0 < s ∧ ∃ Uloc : UG4, (Uloc : M4) * twoByTwoBlockMatrixHet a =
        (s : ℂ) • twoByTwoEmbeddedSurplusMatrix b ι ∧
      (Uloc : M4)ᴴ * ((s : ℂ) • twoByTwoEmbeddedSurplusMatrix b ι) = twoByTwoBlockMatrixHet a := by
  dsimp only
  have hx : 0 < (Fintype.card G : ℝ) * (∏ i : Fin 4, c i) / d :=
    div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Finset.prod_pos fun i _ ↦ hc i)) hd
  obtain ⟨Uloc, hU⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    ((Real.sqrt ((Fintype.card G : ℝ) * (∏ i, c i) / d) : ℂ) •
      twoByTwoEmbeddedSurplusMatrix b ι) (twoByTwoBlockMatrixHet a) <| by
      rw [smul_sqrt_conjTranspose_mul hx.le,
        twoByTwoEmbeddedSurplusMatrix_conjTranspose_mul b ι d hb,
        twoByTwoBlockMatrixHet_conjTranspose_mul a c ha]
      ext α β; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
      field_simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
        Complex.ofReal_ne_zero.mpr hd.ne']
  exact ⟨Real.sqrt_pos.mpr hx, Uloc, hU.symm, by
    rw [hU, ← Matrix.mul_assoc, (unitary_conjTranspose_pair Uloc.property).1, Matrix.one_mul]⟩

/-- **Heterogeneous local ambient `2 × 2` block unitary:** four regular `G`-isometric fine
tensors `a i` and target `b` admit a local unitary intertwining `twoByTwoBlockMatrixHet a` with
`√(|G| · (∏ i, c i) / d)` times `twoByTwoEmbeddedSurplusMatrix b ι`. SCP10, Obs. 6.6. -/
theorem exists_localTwoByTwoAmbientUnitary_het [DecidableEq P]
    (a : Fin 4 → (Fin 4 → G) → P → ℂ) (ha : ∀ i, RegIso (a i))
    (b : (Fin 4 → G) → P → ℂ) (hb : RegIso b) (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧ ∃ d : ℝ, 0 < d ∧ ∃ Uloc : UG4,
      let s := Real.sqrt ((Fintype.card G : ℝ) * (∏ i : Fin 4, c i) / d)
      (Uloc : M4) * twoByTwoBlockMatrixHet a = (s : ℂ) • twoByTwoEmbeddedSurplusMatrix b ι ∧
      (Uloc : M4)ᴴ * ((s : ℂ) • twoByTwoEmbeddedSurplusMatrix b ι) = twoByTwoBlockMatrixHet a := by
  classical
  choose c hc ha_gram using fun i ↦ (ha i).exists_regularSiteGram
  obtain ⟨d, hd, hb_gram⟩ := hb.exists_regularSiteGram
  obtain ⟨_, Uloc, h⟩ :=
    exists_localTwoByTwoAmbientUnitary_het_of_gram a c hc ha_gram b d hd hb_gram ι
  exact ⟨c, hc, d, hd, Uloc, h⟩

/-- Single-site polar-Gram unitary intertwining two regular `G`-isometric tensors `a` and `a₀`. -/
theorem exists_singleSiteGramUnitary [DecidableEq G] [DecidableEq P]
    {a a₀ : (Fin 4 → G) → P → ℂ} {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀)
    (ha : ∀ η θ, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0)
    (ha₀ : ∀ η θ, (∑ s : P, star (a₀ η s) * a₀ θ s) =
      ((c₀ : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0) :
    ∃ W : UGP, ∀ (s : P) (η : Fin 4 → G),
      (∑ t : P, (W : MP) s t * a η t) = (Real.sqrt (c / c₀) : ℂ) * a₀ η s := by
  obtain ⟨W, hW⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq
    ((Real.sqrt (c / c₀) : ℂ) • Matrix.of fun s η ↦ a₀ η s) (Matrix.of fun s η ↦ a η s) <| by
      rw [smul_sqrt_conjTranspose_mul (div_nonneg hc.le hc₀.le)]
      ext η θ; change ((c / c₀ : ℝ) : ℂ) * (∑ s : P, star (a₀ η s) * a₀ θ s) =
        ∑ s : P, star (a η s) * a θ s
      rw [ha₀, ha, Complex.ofReal_div]; field_simp [Complex.ofReal_ne_zero.mpr hc₀.ne']
  exact ⟨W, fun s η ↦ by simpa [Matrix.mul_apply] using congrFun (congrFun hW.symm s) η⟩

private theorem exists_depthOneHetSetup [DecidableEq G] [DecidableEq P] {V FV : Type*}
    {a : FV → (Fin 4 → G) → P → ℂ} {c : FV → ℝ} (hc : ∀ p, 0 < c p) (ha : ∀ p, RegGram (a p) (c p))
    {b : V → (Fin 4 → G) → P → ℂ} {d : V → ℝ} (hd : ∀ v, 0 < d v) (hb : ∀ v, RegGram (b v) (d v))
    {a₀ : (Fin 4 → G) → P → ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (ha₀ : RegGram a₀ c₀)
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ∃ (Wa : FV → UGP) (Wb : V → UGP) (Uhom : UG4),
      (∀ p s η, (∑ t : P, (Wa p : MP) s t * a p η t) = (Real.sqrt (c p / c₀) : ℂ) * a₀ η s) ∧
      (∀ v s η, (∑ t : P, (Wb v : MP) s t * b v η t) = (Real.sqrt (d v / c₀) : ℂ) * a₀ η s) ∧
      (Uhom : M4) * multRegTwoByTwoBlockMatrix (multRegOneSite a₀) =
        (Real.sqrt ((Fintype.card G : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * c₀ ^ 3) : ℂ) •
          multRegTwoByTwoEmbeddedSurplusMatrix (multRegOneSite a₀) (multRegOneEmb ι) := by
  choose Wa hWa using fun p ↦ exists_singleSiteGramUnitary (hc p) hc₀ (ha p) ha₀
  choose Wb hWb using fun v ↦ exists_singleSiteGramUnitary (hd v) hc₀ (hb v) ha₀
  obtain ⟨_, Uhom, hUhom, _⟩ := exists_localTwoByTwoAmbientUnitary_het_of_gram
    (fun _ ↦ a₀) (fun _ ↦ c₀) (fun _ ↦ hc₀) (fun _ ↦ ha₀) a₀ c₀ hc₀ ha₀ ι
  rw [show (Fintype.card G : ℝ) * (∏ _ : Fin 4, c₀) / c₀ = (Fintype.card G : ℝ) * c₀ ^ 3 by
    simp [Finset.prod_const]; field_simp [hc₀.ne']] at hUhom
  refine ⟨Wa, Wb, Uhom, hWa, hWb, ?_⟩
  ext σ α
  have h := congrFun (congrFun hUhom σ) (fun i ↦ ((α i).1.1, (α i).2.1))
  have hblk (τ : Fin 4 → P) : multRegTwoByTwoBlockMatrix (multRegOneSite a₀) τ α =
      twoByTwoBlockMatrixHet (fun _ ↦ a₀) τ (fun i ↦ ((α i).1.1, (α i).2.1)) := by
    let e4 : (Fin 4 → G) ≃ (Fin 4 → G × Fin 1) :=
      (Equiv.refl (Fin 4)).arrowCongr (multRegOneEquiv G)
    change (∑ x : Fin 4 → G × Fin 1, _) = ∑ x : Fin 4 → G, _
    rw [← e4.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.prod_congr rfl fun i _ ↦
      congrArg (a₀ · _) (funext fun j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_one, one_pow,
    mul_one, hblk] at h ⊢
  exact h

end HeterogeneousLocalBlockUnitary

/-! ### Site-dependent depth-1 product unitary, factorization, and closed-form scale -/
section DepthOneSiteDependentUnitary
variable {V FV P : Type*}
local notation "M4" => Matrix (Fin 4 → P) (Fin 4 → P) ℂ
local notation "MP" => Matrix P P ℂ
local notation "UG4" => Matrix.unitaryGroup (Fin 4 → P) ℂ
local notation "UGP" => Matrix.unitaryGroup P ℂ

/-- Positive scale `(∏_p √(c p)) · (∏_v √(d v))⁻¹ · (√|G|)^k`. SCP10, Obs. 6.6. -/
def twoByTwoInhomogeneousScale (G : Type*) [Fintype G] {V FV : Type*} [Fintype V] [Fintype FV]
    (k : ℕ) (c : FV → ℝ) (d : V → ℝ) : ℝ :=
  (∏ p : FV, Real.sqrt (c p)) * (∏ v : V, Real.sqrt (d v))⁻¹ * Real.sqrt (Fintype.card G : ℝ) ^ k

/-- The inhomogeneous renormalization scale is strictly positive for positive constants. SCP10. -/
theorem twoByTwoInhomogeneousScale_pos {G : Type*} [Group G] [Fintype G] [Fintype V] [Fintype FV]
    (k : ℕ) (c : FV → ℝ) (d : V → ℝ) (hc : ∀ p, 0 < c p) (hd : ∀ v, 0 < d v) :
    0 < twoByTwoInhomogeneousScale G k c d :=
  mul_pos (mul_pos (Finset.prod_pos fun p _ ↦ Real.sqrt_pos.mpr (hc p))
    (inv_pos.mpr (Finset.prod_pos fun v _ ↦ Real.sqrt_pos.mpr (hd v))))
    (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

private theorem physicalStateProduct_smul_left {ι κ : Type*} (r : ℂ) (ψ : EuclideanSpace ℂ ι)
    (Ω : EuclideanSpace ℂ κ) : physicalStateProduct (r • ψ) Ω = r • physicalStateProduct ψ Ω :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct, mul_assoc]

private theorem renorm_fwd_inv_norm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β × γ)) (ψf : EuclideanSpace ℂ α)
    (ψc : EuclideanSpace ℂ β) (Ω : EuclideanSpace ℂ γ) {R : ℝ} (hR : 0 < R) (hω : ‖Ω‖ = 1)
    (hfwd : U ψf = (R : ℂ) • physicalStateProduct ψc Ω) :
    U ψf = (R : ℂ) • physicalStateProduct ψc Ω ∧ U.symm (physicalStateProduct ψc Ω) = (R : ℂ)⁻¹ • ψf
      ∧ U ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω :=
  ⟨hfwd, U.injective (by rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul]),
    LinearIsometry.normalized_physicalStateProduct U.toLinearIsometry _ _ _ hR hω hfwd⟩

section DepthOneFinite
variable [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] [Fintype FV] [DecidableEq FV]

/-- Conjugated local block unitary `(Wb v† ⊗ 1) · Uhom · (⨂_i Wa (tile (v, i)))`. SCP10, 6.6. -/
def conjLocalBlockUnitary (tile : V × Fin 4 ≃ FV) (Uhom : UG4)
    (Wa : FV → UGP) (Wb : V → UGP) (v : V) : UG4 :=
  ⟨Matrix.piKronecker fun i : Fin 4 ↦ ((if i = 0 then (Wb v)⁻¹ else 1 : UGP) : MP),
    piKronecker_mem_unitaryGroup _⟩ * Uhom *
  ⟨Matrix.piKronecker fun i : Fin 4 ↦ (Wa (tile (v, i)) : MP), piKronecker_mem_unitaryGroup _⟩

/-- Depth-1 factorization when coarse target unitaries are trivial: `M_het = M_hom * ⨂ Wa`. -/
theorem twoByTwoDepthOneRenormMatrix_conj_one (tile : V × Fin 4 ≃ FV) (Uhom : UG4)
    (Wa : FV → UGP) :
    twoByTwoDepthOneRenormMatrix tile (conjLocalBlockUnitary tile Uhom Wa (fun _ ↦ 1)) =
      twoByTwoDepthOneRenormMatrix tile (fun _ ↦ Uhom) *
        Matrix.piKronecker (fun p ↦ (Wa p : MP)) := by
  ext p τ; rw [twoByTwoDepthOneRenormMatrix_apply, Matrix.mul_apply]
  simp_rw [twoByTwoDepthOneRenormMatrix_apply, Matrix.piKronecker_apply]
  rw [← (openNetPhysEquiv (P := P) tile).symm.sum_comp]
  let f (v : V) (s : Fin 4 → P) : ℂ := (Uhom : M4) (Fin.cons (p.1 v) (p.2 v)) s *
    ∏ i : Fin 4, (Wa (tile (v, i)) : MP) (s i) (τ (tile (v, i)))
  have hL : (∏ v : V, (conjLocalBlockUnitary tile Uhom Wa (fun _ ↦ 1) v : M4)
      (Fin.cons (p.1 v) (p.2 v)) (fun i ↦ τ (tile (v, i)))) = ∏ v : V, ∑ s : Fin 4 → P, f v s :=
    Finset.prod_congr rfl fun v _ ↦ by
      have hU : (conjLocalBlockUnitary tile Uhom Wa (fun _ ↦ 1) v : M4) =
          (Uhom : M4) * Matrix.piKronecker (fun i : Fin 4 ↦ (Wa (tile (v, i)) : MP)) := by
        change (Matrix.piKronecker _ : M4) * (Uhom : M4) * Matrix.piKronecker _ = _
        rw [show (fun i : Fin 4 ↦ ((if i = 0 then (1 : UGP)⁻¹ else 1 : UGP) : MP)) = fun _ ↦ 1 from
          funext fun i ↦ by split_ifs <;> simp, Matrix.piKronecker_one, Matrix.one_mul]
      rw [hU, Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Matrix.piKronecker_apply]
  rw [hL, Fintype.prod_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← tile.prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ congrArg₂ (· * ·)
    (congrArg _ (funext fun i ↦ by simp [openNetPhysEquiv]))
    (Finset.prod_congr rfl fun i _ ↦ by simp [openNetPhysEquiv])

private theorem twoByTwoDepthOneRenormUnitary_conj_apply
    (tile : V × Fin 4 ≃ FV) (Uhom : UG4) (Wa : FV → UGP) (Wb : V → UGP)
    (ψ : EuclideanSpace ℂ (FV → P)) (ψc : EuclideanSpace ℂ (V → P))
    (Ω : EuclideanSpace ℂ (V → Fin 3 → P)) (r : ℂ)
    (hstep : openNetRenormUnitary tile Uhom (onSiteUnitary Wa ψ) = r • physicalStateProduct ψc Ω) :
    twoByTwoDepthOneRenormUnitary tile (conjLocalBlockUnitary tile Uhom Wa Wb) ψ =
      r • physicalStateProduct ((onSiteUnitary Wb).symm ψc) Ω := by
  classical
  let S := twoByTwoDepthOneSplitEquiv (P := P) tile
  let Ql (v : V) : M4 := Matrix.piKronecker fun i : Fin 4 ↦ if i = 0 then (Wb v : MP)ᴴ else 1
  have hfac : twoByTwoDepthOneAmbientMatrix (P := P) tile
        (fun v ↦ (conjLocalBlockUnitary tile Uhom Wa Wb v : M4)) =
      twoByTwoDepthOneAmbientMatrix (P := P) tile Ql *
        (openNetAmbientMatrix (P := P) tile Uhom * Matrix.piKronecker fun p ↦ (Wa p : MP)) := by
    rw [show Matrix.piKronecker (fun p ↦ (Wa p : MP)) = twoByTwoDepthOneAmbientMatrix (P := P)
        tile (fun v ↦ Matrix.piKronecker fun i ↦ (Wa (tile (v, i)) : MP)) by
      ext σ τ; simp only [twoByTwoDepthOneAmbientMatrix, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.piKronecker_apply]
      rw [← tile.prod_comp, Fintype.prod_prod_type]; rfl]
    unfold openNetAmbientMatrix twoByTwoDepthOneAmbientMatrix
    rw [← Matrix.reindex_mul, ← Matrix.reindex_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    refine congrArg _ (congrArg Matrix.piKronecker (funext fun v ↦ ?_))
    change Matrix.piKronecker _ * (Uhom : M4) * _ = _
    rw [show (fun i : Fin 4 ↦ ((if i = 0 then (Wb v)⁻¹ else 1 : UGP) : MP)) =
        fun i : Fin 4 ↦ if i = 0 then (Wb v : MP)ᴴ else 1 from
          funext fun i ↦ by split_ifs <;> rfl, Matrix.mul_assoc]
  apply WithLp.ofLp_injective 2; funext ⟨σc, rA⟩
  change (twoByTwoDepthOneAmbientMatrix (P := P) tile _ *ᵥ ψ.ofLp) (S.symm (σc, rA)) = _
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp only [twoByTwoDepthOneAmbientMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.piKronecker_apply]
  rw [← S.symm.sum_comp, Fintype.sum_prod_type]
  have hS (p : (V → P) × (V → Fin 3 → P)) :
      openNetPhysEquiv (P := P) tile (S.symm p) = fun v ↦ Fin.cons (p.1 v) (p.2 v) :=
    funext fun v ↦ by simp [S, twoByTwoDepthOneSplitEquiv, twoByTwoBlockSplitEquiv]
  have hQl (σ' : V → P) (r' : V → Fin 3 → P) :
      (∏ v : V, Ql v (Fin.cons (σc v) (rA v)) (Fin.cons (σ' v) (r' v))) =
        (∏ v, (Wb v : MP)ᴴ (σc v) (σ' v)) * if rA = r' then 1 else 0 := by
    simp only [Ql, Matrix.piKronecker_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, Fin.succ_ne_zero, Matrix.one_apply, Fintype.prod_boole, Finset.prod_mul_distrib,
      ← funext_iff]
  have hst (p : (V → P) × (V → Fin 3 → P)) : (openNetAmbientMatrix (P := P) tile Uhom *ᵥ
      (Matrix.piKronecker (fun q ↦ (Wa q : MP)) *ᵥ ψ.ofLp)) (S.symm p) =
        r * (ψc.ofLp p.1 * Ω.ofLp p.2) := by
    change ((openNetRenormUnitary tile Uhom) ((onSiteUnitary Wa) ψ)).ofLp p = _; rw [hstep]; rfl
  simp only [openNetAmbientMatrix, twoByTwoDepthOneAmbientMatrix, Matrix.reindex_apply,
    Equiv.symm_symm] at hst
  rw [Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun r' _ ↦ by rw [hS, hS, hQl, hst]]
  have hsum (σ' : V → P) : (∑ r' : V → Fin 3 → P, ((∏ v, (Wb v : MP)ᴴ (σc v) (σ' v)) *
      if rA = r' then 1 else 0) * (r * (ψc.ofLp σ' * Ω.ofLp r'))) =
      r * ((∏ v, (Wb v : MP)ᴴ (σc v) (σ' v)) * ψc.ofLp σ' * Ω.ofLp rA) := by
    rw [Finset.sum_eq_single rA]; · simp only [↓reduceIte, mul_one]; ring
    · exact fun r' _ hr' ↦ by simp [Ne.symm hr']
    · simp only [Finset.mem_univ, not_true_eq_false, Matrix.conjTranspose_apply, RCLike.star_def,
        ↓reduceIte, mul_one, mul_eq_zero, IsEmpty.forall_iff]
  simp_rw [hsum, ← Finset.mul_sum, ← Finset.sum_mul]
  change r * _ = r * (((Matrix.piKronecker fun v ↦ (Wb v : MP))ᴴ *ᵥ ψc.ofLp) σc * Ω.ofLp rA)
  simp only [Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mulVec_apply]

private theorem onSiteUnitary_weightedProd {G I : Type*} [Fintype I]
    (a : V → (Fin 4 → G) → P → ℂ) (a₀ : (Fin 4 → G) → P → ℂ) (W : V → UGP) (r : V → ℝ)
    (hW : ∀ v s η, (∑ t : P, (W v : MP) s t * a v η t) = (r v : ℂ) * a₀ η s)
    (w : I → ℂ) (cfg : I → V → Fin 4 → G) :
    onSiteUnitary W (WithLp.toLp 2 fun σ ↦ ∑ η : I, w η * ∏ v : V, a v (cfg η v) (σ v)) =
      ((∏ v : V, r v : ℝ) : ℂ) •
        WithLp.toLp 2 fun σ ↦ ∑ η : I, w η * ∏ v : V, a₀ (cfg η v) (σ v) := by
  classical
  apply WithLp.ofLp_injective 2; funext σ
  change (Matrix.piKronecker (fun v ↦ (W v : MP)) *ᵥ fun τ ↦ ∑ η, w η * ∏ v, a v (cfg η v) (τ v))
    σ = ((∏ v : V, r v : ℝ) : ℂ) * ∑ η : I, w η * ∏ v : V, a₀ (cfg η v) (σ v)
  simp only [Matrix.piKronecker_mulVec_apply]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_prod]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [show (∑ τ : V → P, (∏ v, (W v : MP) (σ v) (τ v)) * (w η * ∏ v, a v (cfg η v) (τ v))) =
      w η * ∏ v, ∑ t : P, (W v : MP) (σ v) t * a v (cfg η v) t by
    rw [Fintype.prod_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [mul_left_comm, ← Finset.prod_mul_distrib]]
  simp_rw [hW, Finset.prod_mul_distrib]; ring

/-- Heterogeneous depth-1 renormalization step from on-site equalization and homogeneous step. -/
theorem depthOne_het_step {G : Type*} [Group G] [Fintype G] (tile : V × Fin 4 ≃ FV)
    {c : FV → ℝ} (hc : ∀ p, 0 < c p) {d : V → ℝ} (hd : ∀ v, 0 < d v)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (Wa : FV → UGP) (Wb : V → UGP) (Uhom : UG4) (m k : ℕ)
    (hVE : Fintype.card V + m = k) {ψf ψf0 : EuclideanSpace ℂ (FV → P)}
    {ψc ψc0 : EuclideanSpace ℂ (V → P)} {Ω : EuclideanSpace ℂ (V → Fin 3 → P)}
    (hWa_eq : onSiteUnitary Wa ψf = ((∏ p : FV, Real.sqrt (c p / c₀) : ℝ) : ℂ) • ψf0)
    (hWb_eq : onSiteUnitary Wb ψc = ((∏ v : V, Real.sqrt (d v / c₀) : ℝ) : ℂ) • ψc0)
    (hstep0 : openNetRenormUnitary tile Uhom ψf0 =
      ((Real.sqrt ((Fintype.card G : ℝ) * c₀ ^ 3) ^ Fintype.card V *
        Real.sqrt (Fintype.card G : ℝ) ^ m : ℝ) : ℂ) • physicalStateProduct ψc0 Ω) :
    twoByTwoDepthOneRenormUnitary tile (conjLocalBlockUnitary tile Uhom Wa Wb) ψf =
      (twoByTwoInhomogeneousScale G k c d : ℂ) • physicalStateProduct ψc Ω := by
  have hWb_symm : (onSiteUnitary Wb).symm ψc0 =
      ((∏ v : V, Real.sqrt (c₀ / d v) : ℝ) : ℂ) • ψc := (onSiteUnitary Wb).injective <| by
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hWb_eq, smul_smul, ← Complex.ofReal_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun v _ ↦ by
        rw [← Real.sqrt_mul (div_nonneg hc₀.le (hd v).le), div_mul_div_cancel₀ (hd v).ne',
          div_self hc₀.ne', Real.sqrt_one]), Complex.ofReal_one, one_smul]
  rw [← hVE, twoByTwoDepthOneRenormUnitary_conj_apply tile Uhom Wa Wb ψf ψc0 Ω _
      (by rw [hWa_eq, map_smul, hstep0, smul_smul, ← Complex.ofReal_mul]),
    hWb_symm, physicalStateProduct_smul_left, smul_smul, ← Complex.ofReal_mul]
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_; unfold twoByTwoInhomogeneousScale
  simp_rw [Real.sqrt_div (hc _).le, Real.sqrt_div hc₀.le, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
    show Fintype.card FV = 4 * Fintype.card V by
      rw [← Fintype.card_congr tile, Fintype.card_prod, Fintype.card_fin, mul_comm]]
  have hpow : (Real.sqrt c₀ ^ (4 * Fintype.card V))⁻¹ *
      (Real.sqrt c₀ ^ (3 * Fintype.card V) * Real.sqrt c₀ ^ Fintype.card V) = 1 := by
    rw [← pow_add, show 3 * Fintype.card V + Fintype.card V = 4 * Fintype.card V by omega,
      inv_mul_cancel₀ (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr hc₀))]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), show Real.sqrt (c₀ ^ 3) = Real.sqrt c₀ ^ 3 by
      rw [pow_succ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc₀.le, pow_succ, sq,
        Real.mul_self_sqrt hc₀.le], mul_pow, ← pow_mul, pow_add]
  linear_combination (∏ p : FV, Real.sqrt (c p)) * (∏ v : V, Real.sqrt (d v))⁻¹ *
    Real.sqrt (Fintype.card G : ℝ) ^ Fintype.card V * Real.sqrt (Fintype.card G : ℝ) ^ m * hpow
end DepthOneFinite
end DepthOneSiteDependentUnitary

/-! ### Closed twisted torus inhomogeneous depth-1 renormalization (`w, h ≥ 1`) -/
section InhomogeneousTorus
variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "M4" => Matrix (Fin 4 → P) (Fin 4 → P) ℂ
local notation "UG4" => Matrix.unitaryGroup (Fin 4 → P) ℂ

/-- Site-dependent native torus PEPS closure state `(g, h) ∈ G × G`. SCP10, 5.6, 6.6. -/
def torusGClosureHet {w h : ℕ} [NeZero w] [NeZero h]
    (a : TorusVertex w h → (Fin 4 → G) → P → ℂ) (g h' : G) :
    EuclideanSpace ℂ (TorusVertex w h → P) :=
  WithLp.toLp 2 fun σ ↦ torusBondNetwork (fun v c ↦ a v ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v))
    (torusHorizontalClosure (leftRegularMatrix G) h') (torusVerticalClosure (leftRegularMatrix G) g)

/-- On-site product unitary `⨂ W_v` rescales heterogeneous torus closure `a` to homogeneous `a₀`. -/
theorem onSiteUnitary_torusGClosureHet [DecidableEq P] {w h : ℕ} [NeZero w] [NeZero h]
    (a : TorusVertex w h → (Fin 4 → G) → P → ℂ) (a₀ : (Fin 4 → G) → P → ℂ)
    (W : TorusVertex w h → Matrix.unitaryGroup P ℂ) (r : TorusVertex w h → ℝ)
    (hW : ∀ v s η, (∑ t : P, (W v : Matrix P P ℂ) s t * a v η t) = (r v : ℂ) * a₀ η s) (g h' : G) :
    onSiteUnitary W (torusGClosureHet a g h') = ((∏ v : TorusVertex w h, r v : ℝ) : ℂ) •
      WithLp.toLp 2 (torusGClosure (width := w) (height := h) (leftRegularMatrix G)
        (fun t' r' d l ↦ a₀ ![t', r', d, l]) g h') :=
  onSiteUnitary_weightedProd a a₀ W r hW (fun β : TorusVertex w h → G × G × G × G ↦ ∏ v,
      torusHorizontalClosure (leftRegularMatrix G) h' v (β v).2.1 (β v).1 *
        torusVerticalClosure (leftRegularMatrix G) g v (β v).2.2.2 (β v).2.2.1)
    (fun β v ↦ ![(β v).2.2.2, (β v).1, (β (v.1, v.2 - 1)).2.2.1, (β (v.1 - 1, v.2)).2.1])

/-- Every native closure `(g, h)` of a site-dependent regular `G`-isometric torus PEPS is nonzero
for all `w, h ≥ 1`. Source: SCP10, Theorem 5.9. -/
theorem torusGClosureHet_ne_zero {w h : ℕ} [NeZero w] [NeZero h]
    (a : TorusVertex w h → (Fin 4 → G) → P → ℂ) (ha : ∀ v, RegIso (a v)) (g h' : G) :
    torusGClosureHet a g h' ≠ 0 := by
  classical
  choose c hc ha_gram using fun v ↦ (ha v).exists_regularSiteGram
  choose W hW using fun v ↦
    exists_singleSiteGramUnitary (hc v) (hc (0, 0)) (ha_gram v) (ha_gram (0, 0))
  intro h0; have h1 := onSiteUnitary_torusGClosureHet a (a (0, 0)) W _ hW g h'
  rw [h0, map_zero] at h1
  exact (ha (0, 0)).regularFourLegClosure_ne_zero g h' (congrArg WithLp.ofLp
    ((smul_eq_zero.mp h1.symm).resolve_left (prod_sqrt_div_ne_zero hc (hc (0, 0)))))

private theorem exists_torusHetUnitary_of_gram [DecidableEq P]
    {a : FV → (Fin 4 → G) → P → ℂ} {c : FV → ℝ} (hc : ∀ p, 0 < c p) (ha : ∀ p, RegGram (a p) (c p))
    {b : TV → (Fin 4 → G) → P → ℂ} {d : TV → ℝ} (hd : ∀ v, 0 < d v) (hb : ∀ v, RegGram (b v) (d v))
    {a₀ : (Fin 4 → G) → P → ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (ha₀ : RegGram a₀ c₀)
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    ∃ Uloc : TV → UG4, ∀ g h : G,
      twoByTwoDepthOneRenormUnitary (kitaevPeriodicTilingEquiv (width := width) (height := height))
        Uloc (torusGClosureHet a g h) =
      (twoByTwoInhomogeneousScale G (3 * (width * height)) c d : ℂ) •
        physicalStateProduct (torusGClosureHet b g h)
          (twoByTwoEmbeddedBellState (width := width) (height := height) ι) := by
  let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  obtain ⟨Wa, Wb, Uhom, hWa, hWb, hUhom⟩ := exists_depthOneHetSetup hc ha hd hb hc₀ ha₀ ι
  have hV : Fintype.card TV = width * height := by simp [TorusVertex, ZMod.card]
  have hE : Fintype.card (TorusLabelledBond width height) = 2 * (width * height) := by
    simp [TorusLabelledBond, TorusVertex, ZMod.card, mul_comm]
  exact ⟨conjLocalBlockUnitary tile Uhom Wa Wb, fun g h ↦
    depthOne_het_step (G := G) tile hc hd hc₀ Wa Wb Uhom (2 * (width * height)) _ (by omega)
      (onSiteUnitary_torusGClosureHet a a₀ Wa _ hWa g h)
      (onSiteUnitary_torusGClosureHet b a₀ Wb _ hWb g h) (by
        have hstep := (multRegTwoByTwoRenormUnitary_torus (w := width) (h := height)
          (multRegOneSite a₀) (multRegOneEmb ι) c₀ hc₀ Uhom hUhom g h).1
        simpa only [torusGClosure_multRegOneSite, multRegOpenNetScale, Nat.cast_one, one_pow,
          mul_one, hE] using hstep)⟩

/-- **Inhomogeneous closed twisted torus depth-1 unitary (`w, h ≥ 1`):**
maps every native closure `(g, h)` and coherent sum onto `Ψ_c(b; g, h) ⊗ Ω_anc` with scale
`(∏_p √(c p)) · (∏_v √(d v))⁻¹ · (√|G|)^{3wh}`. SCP10, 5.6, 5.9, 6.6. -/
theorem exists_regularTwoByTwoInhomogeneousUnitary_torus [DecidableEq P]
    (a : FV → (Fin 4 → G) → P → ℂ) (ha : ∀ p, RegIso (a p))
    (b : TV → (Fin 4 → G) → P → ℂ) (hb : ∀ v, RegIso (b v)) :
    ∃ c : FV → ℝ, (∀ p, 0 < c p) ∧ ∃ d : TV → ℝ, (∀ v, 0 < d v) ∧
      ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P), ∃ Uloc : TV → UG4,
        let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
        let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
        let Ω := twoByTwoEmbeddedBellState (width := width) (height := height) ι
        let R := twoByTwoInhomogeneousScale G (3 * (width * height)) c d
        ‖Ω‖ = 1 ∧
          (∀ g h : G, let ψf := torusGClosureHet a g h; let ψc := torusGClosureHet b g h
            ψf ≠ 0 ∧ ψc ≠ 0 ∧ Uren ψf = (R : ℂ) • physicalStateProduct ψc Ω ∧
              Uren.symm (physicalStateProduct ψc Ω) = (R : ℂ)⁻¹ • ψf ∧
              Uren ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω) ∧
          ∀ z : G × G → ℂ, let x := ∑ p : G × G, z p • torusGClosureHet a p.1 p.2
            let y := ∑ p : G × G, z p • torusGClosureHet b p.1 p.2
            Uren x = (R : ℂ) • physicalStateProduct y Ω ∧ (x ≠ 0 ↔ y ≠ 0) ∧
              Uren.symm (physicalStateProduct y Ω) = (R : ℂ)⁻¹ • x ∧
              Uren ((‖x‖ : ℂ)⁻¹ • x) = physicalStateProduct ((‖y‖ : ℂ)⁻¹ • y) Ω := by
  dsimp only; let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let ι := regularFourLegSurplusAncillaEmb (hb (0, 0))
  choose c hc ha_gram using fun p ↦ (ha p).exists_regularSiteGram
  choose d hd hb_gram using fun v ↦ (hb v).exists_regularSiteGram
  obtain ⟨Uloc, hcl⟩ := exists_torusHetUnitary_of_gram hc ha_gram hd hb_gram (hd (0, 0))
    (hb_gram (0, 0)) ι
  have hω := norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι
  have hRpos := twoByTwoInhomogeneousScale_pos (G := G) (3 * (width * height)) c d hc hd
  refine ⟨c, hc, d, hd, ι, Uloc, hω, fun g h ↦ ⟨torusGClosureHet_ne_zero a ha g h,
    torusGClosureHet_ne_zero b hb g h, renorm_fwd_inv_norm _ _ _ _ hRpos hω (hcl g h)⟩, fun z ↦ ?_⟩
  obtain ⟨hcoh, hiff, hcnorm⟩ := LinearIsometry.coherent_physicalStateProduct
    (twoByTwoDepthOneRenormUnitary tile Uloc).toLinearIsometry
    (fun p : G × G ↦ torusGClosureHet a p.1 p.2) (fun p : G × G ↦ torusGClosureHet b p.1 p.2)
    _ hRpos hω (fun p ↦ hcl p.1 p.2) z
  exact ⟨hcoh, hiff, (renorm_fwd_inv_norm _ _ _ _ hRpos hω hcoh).2.1, hcnorm⟩
end InhomogeneousTorus

/-! ### Inhomogeneous open-boundary rectangle and twisted cylinder (`w, h ≥ 1`) -/
section InhomogeneousOpenAndCylinder
variable {G P V FV E B BF : Type*}
local notation "M4" => Matrix (Fin 4 → P) (Fin 4 → P) ℂ
local notation "UG4" => Matrix.unitaryGroup (Fin 4 → P) ℂ
local notation "ORV" => OpenRectVertex
local notation "ORB" => OpenRectBoundary
local notation "CV" => CylVertex
local notation "CB" => CylBoundary

/-- The label of a boundary half-bond from pairs of labels, where `e` enumerates the half-bonds in
pairs. -/
def splitPair (e : B × Fin 2 ≃ BF) (β : B → G × G) (b : BF) : G :=
  let p := e.symm b; if p.2 = 0 then (β p.1).1 else (β p.1).2

private theorem range_splitPair {α : Type*} (e : B × Fin 2 ≃ BF) (f : (BF → G) → α) :
    Set.range (fun β ↦ f (splitPair e β)) = Set.range f := by
  ext x; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨βf, hβf⟩ ↦ ⟨fun b ↦ (βf (e (b, 0)), βf (e (b, 1))),
    by dsimp only; rw [← hβf]; congr 1; funext b'; obtain ⟨⟨b, k⟩, rfl⟩ := e.surjective b'
       fin_cases k <;> simp [splitPair]⟩⟩

private theorem openNet_linComb {ι κ : Type*} {α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) {f : ι → EuclideanSpace ℂ α}
    {g : ι → EuclideanSpace ℂ κ} {R : ℝ} (hR : 0 < R) (h : ∀ i, U (f i) = (R : ℂ) • g i)
    (z : ι → ℂ) :
    U (∑ i, z i • f i) = (R : ℂ) • ∑ i, z i • g i ∧
      U.symm (∑ i, z i • g i) = (R : ℂ)⁻¹ • ∑ i, z i • f i ∧
      U ((‖∑ i, z i • f i‖ : ℂ)⁻¹ • ∑ i, z i • f i) =
        (‖∑ i, z i • g i‖ : ℂ)⁻¹ • ∑ i, z i • g i := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hU : U (∑ i, z i • f i) = (R : ℂ) • ∑ i, z i • g i := by
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, h i, smul_comm]
  have hnorm : ‖∑ i, z i • f i‖ = R * ‖∑ i, z i • g i‖ := by
    rw [← U.norm_map, hU, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine ⟨hU, U.injective ?_, ?_⟩
  · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hU, smul_smul, inv_mul_cancel₀ hR',
      one_smul]
  · rw [map_smul, hU, hnorm, smul_smul, Complex.ofReal_mul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hR', one_mul]

private theorem openNet_subspace_map_one [Group G] {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [Fintype γ] (U : EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (ψf : (B → G × G) → EuclideanSpace ℂ γ)
    (ψc : (B → G) → EuclideanSpace ℂ ι) (Ω : (B → G) → EuclideanSpace ℂ κ)
    {R : ℝ} (hR : 0 < R)
    (hstep : ∀ β, U (ψf β) = (R : ℂ) •
      physicalStateProduct (ψc (Prod.fst ∘ β)) (Ω fun b ↦ (β b).1⁻¹ * (β b).2)) :
    Submodule.map U.toLinearMap (Submodule.span ℂ (Set.range ψf)) =
      physicalSubspaceProduct (Submodule.span ℂ (Set.range ψc))
        (Submodule.span ℂ (Set.range Ω)) := by
  have h := multRegOpenNet_subspace_map (G := G) (r := 1) U
    (fun β ↦ ψf fun b ↦ ((β b).1.1, (β b).2.1)) (fun β ↦ ψc fun b ↦ (β b).1)
    (fun δ ↦ Ω fun b ↦ (δ b).1) hR (fun β ↦ hstep _)
  have h1 : Set.range (fun β : B → (G × Fin 1) × (G × Fin 1) ↦ ψf fun b ↦ ((β b).1.1, (β b).2.1)) =
      Set.range ψf := by
    ext x; exact ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨β, hβ⟩ ↦ ⟨fun b ↦ (((β b).1, 0), ((β b).2, 0)), hβ⟩⟩
  have h2 : Set.range (fun β : B → G × Fin 1 ↦ ψc fun b ↦ (β b).1) = Set.range ψc := by
    ext x; exact ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨β, hβ⟩ ↦ ⟨fun b ↦ (β b, 0), hβ⟩⟩
  have h3 : Set.range (fun δ : B → G × Fin 1 ↦ Ω fun b ↦ (δ b).1) = Set.range Ω := by
    ext x; exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨_, hδ⟩, fun ⟨δ, hδ⟩ ↦ ⟨fun b ↦ (δ b, 0), hδ⟩⟩
  rwa [h1, h2, h3] at h

variable [Group G] [Fintype G]

/-- Embedded ancilla state on the `w × h` open rectangle (`r = 1`). SCP10, Obs. 6.5–6.6. -/
abbrev openRectEmbeddedAncillaState [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h]
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (δ : ORB w h → G) : EuclideanSpace ℂ (ORV w h → Fin 3 → P) :=
  multRegOpenNetEmbeddedAncilla (openRectLegEquiv w h) (multRegOneEmb ι) (fun b ↦ (δ b, 0))

/-- Embedded ancilla state on the `w × h` cylinder (`r = 1`). SCP10, Obs. 6.5–6.6. -/
abbrev cylEmbeddedAncillaState [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h]
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (δ : CB w → G) : EuclideanSpace ℂ (CV w h → Fin 3 → P) :=
  multRegOpenNetEmbeddedAncilla (cylLegEquiv w h) (multRegOneEmb ι) (fun b ↦ (δ b, 0))

/-- Site-dependent open four-valent regular PEPS state with twists `tw` and boundary `β`. SCP10. -/
def openNetStateHet [Fintype V] [Fintype E] [DecidableEq E] (leg : (E × Bool) ⊕ B ≃ V × Fin 4)
    (tw : E → G) (a : V → (Fin 4 → G) → P → ℂ) (β : B → G) : EuclideanSpace ℂ (V → P) :=
  WithLp.toLp 2 fun σ ↦ ∑ η : E → G, ∏ v : V, a v (openLegConfig leg tw η β v) (σ v)

private theorem onSiteUnitary_openNetStateHet [Fintype P] [DecidableEq P] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (leg : (E × Bool) ⊕ B ≃ V × Fin 4)
    (tw : E → G) (a : V → (Fin 4 → G) → P → ℂ) (a₀ : (Fin 4 → G) → P → ℂ)
    (W : V → Matrix.unitaryGroup P ℂ) (r : V → ℝ)
    (hW : ∀ v s η, (∑ t : P, (W v : Matrix P P ℂ) s t * a v η t) = (r v : ℂ) * a₀ η s)
    (β : B → G) :
    onSiteUnitary W (openNetStateHet leg tw a β) =
      ((∏ v : V, r v : ℝ) : ℂ) • multRegOpenNetState leg tw (multRegOneSite a₀)
        (fun b ↦ (β b, 0)) := by
  rw [multRegOpenNetState_one]
  simpa only [openNetStateHet, one_mul] using
    onSiteUnitary_weightedProd a a₀ W r hW (fun _ : E → G ↦ (1 : ℂ))
      (fun η v ↦ openLegConfig leg tw η β v)

private theorem finrank_span_openNetStateHet_eq [Fintype P] [Fintype V] [Fintype E] [DecidableEq E]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G) (a : V → (Fin 4 → G) → P → ℂ)
    (ha : ∀ v, RegIso (a v)) (v₀ : V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (openNetStateHet leg tw a))) =
      Module.finrank ℂ (Submodule.span ℂ (Set.range
        (multRegOpenNetState leg tw (multRegOneSite (a v₀))))) := by
  classical
  choose c hc ha_gram using fun v ↦ (ha v).exists_regularSiteGram
  choose W hW using fun v ↦ exists_singleSiteGramUnitary (hc v) (hc v₀) (ha_gram v) (ha_gram v₀)
  have hrange : Set.range (fun β : B → G ↦ multRegOpenNetState leg tw (multRegOneSite (a v₀))
        (fun b ↦ (β b, 0))) =
      Set.range (multRegOpenNetState leg tw (multRegOneSite (a v₀))) := by
    ext x; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨β, hβ⟩ ↦ ⟨fun b ↦ (β b).1, ?_⟩⟩
    rw [← hβ]; dsimp only; congr 1; funext b; exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [← hrange]
  exact (submoduleIsometryEquiv (onSiteUnitary W) _ _ (map_span_range_eq_of_smul
    (onSiteUnitary W).toLinearMap (prod_sqrt_div_ne_zero hc (hc v₀))
    (onSiteUnitary_openNetStateHet leg tw a (a v₀) W _ hW))).toLinearEquiv.finrank_eq

/-- Site-dependent open-boundary regular PEPS state on `w × h` (`w, h ≥ 1`). SCP10, Obs. 6.6. -/
def openRectRegularStateHet (w h : ℕ) [NeZero w] [NeZero h]
    (a : ORV w h → (Fin 4 → G) → P → ℂ) (β : ORB w h → G) : EuclideanSpace ℂ (ORV w h → P) :=
  openNetStateHet (openRectLegEquiv w h) (fun _ ↦ 1) a β

/-- Site-dependent fine open-rectangle state on `(2w) × (2h)` (`w, h ≥ 1`). SCP10, Obs. 6.6. -/
def openRectFineStateHet (w h : ℕ) [NeZero w] [NeZero h]
    (a : ORV (w * 2) (h * 2) → (Fin 4 → G) → P → ℂ) (β : ORB w h → G × G) :
    EuclideanSpace ℂ (ORV (w * 2) (h * 2) → P) :=
  openRectRegularStateHet (w * 2) (h * 2) a (splitPair (openRectFineBoundaryEquiv w h) β)

/-- Boundary-to-bulk physical image of a site-dependent `w × h` open-rectangle regular PEPS. -/
def openRectBoundaryImageHet (w h : ℕ) [NeZero w] [NeZero h] (a : ORV w h → (Fin 4 → G) → P → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (ORV w h → P)) :=
  Submodule.span ℂ (Set.range (openRectRegularStateHet w h a))

/-- Exact dimension `|G|^{2(w+h) - 1}` of `openRectBoundaryImageHet w h a` (`w, h ≥ 1`). SCP10. -/
theorem finrank_openRectBoundaryImageHet [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : ORV w h → (Fin 4 → G) → P → ℂ) (ha : ∀ v, RegIso (a v)) :
    Module.finrank ℂ (openRectBoundaryImageHet w h a) = Fintype.card G ^ (2 * (w + h) - 1) := by
  let v₀ : ORV w h := (⟨0, NeZero.pos w⟩, ⟨0, NeZero.pos h⟩)
  rw [show Module.finrank ℂ (openRectBoundaryImageHet w h a) = _ from
      finrank_span_openNetStateHet_eq (openRectLegEquiv w h) (fun _ ↦ 1) a ha v₀,
    show Submodule.span ℂ (Set.range (multRegOpenNetState (openRectLegEquiv w h) (fun _ ↦ 1)
        (multRegOneSite (a v₀)))) =
      multRegOpenRectBoundaryImage w h (multRegOneSite (a v₀)) by
        unfold multRegOpenRectBoundaryImage; congr!]
  simpa only [one_pow, mul_one] using
    finrank_multRegOpenRectBoundaryImage w h (multRegOneSite (a v₀))
      (isGIsometric_multRegOneSite (ha v₀))

/-- **Inhomogeneous open-rectangle `(2w) × (2h)` depth-1 unitary (`w, h ≥ 1`):**
maps `Im Ψ_f^{open}(a)` isometrically onto `Im Ψ_c^{open}(b) ⊗ L_anc^{open}`
(`|G|^{4(w+h)-1} = |G|^{2(w+h)-1} · |G|^{2(w+h)}`). SCP10, Obs. 6.5–6.6. -/
theorem exists_regularTwoByTwoInhomogeneousUnitary_openRect [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : ORV (w * 2) (h * 2) → (Fin 4 → G) → P → ℂ)
    (ha : ∀ p, RegIso (a p)) (b : ORV w h → (Fin 4 → G) → P → ℂ) (hb : ∀ v, RegIso (b v)) :
    let Imf := openRectBoundaryImageHet (w * 2) (h * 2) a; let Imc := openRectBoundaryImageHet w h b
    ∃ c : ORV (w * 2) (h * 2) → ℝ, (∀ p, 0 < c p) ∧ ∃ d : ORV w h → ℝ, (∀ v, 0 < d v) ∧
      ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P), ∃ Uloc : ORV w h → UG4,
        let Uren := twoByTwoDepthOneRenormUnitary (openRectTilingEquiv w h) Uloc
        let Ω := openRectEmbeddedAncillaState w h (G := G) ι
        let Lanc := Submodule.span ℂ (Set.range Ω)
        let R := twoByTwoInhomogeneousScale G (3 * w * h - w - h) c d
        Orthonormal ℂ Ω ∧
          (∀ β : ORB w h → G × G,
            let ψf := openRectFineStateHet w h a β; let δ := fun e ↦ (β e).1⁻¹ * (β e).2
            let ψc := openRectRegularStateHet w h b (Prod.fst ∘ β)
            Uren ψf = (R : ℂ) • physicalStateProduct ψc (Ω δ) ∧
              Uren.symm (physicalStateProduct ψc (Ω δ)) = (R : ℂ)⁻¹ • ψf ∧
              Uren ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ)) ∧
          (∀ z : (ORB w h → G × G) → ℂ,
            let x := ∑ β, z β • openRectFineStateHet w h a β
            let y := ∑ β, z β • physicalStateProduct (openRectRegularStateHet w h b (Prod.fst ∘ β))
              (Ω fun e ↦ (β e).1⁻¹ * (β e).2)
            Uren x = (R : ℂ) • y ∧ Uren.symm y = (R : ℂ)⁻¹ • x ∧
              Uren ((‖x‖ : ℂ)⁻¹ • x) = (‖y‖ : ℂ)⁻¹ • y) ∧
          Submodule.map Uren.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
          (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc, ∀ x : Imf, (Φ x).val = Uren x.val) ∧
          Module.finrank ℂ Imf = Fintype.card G ^ (4 * (w + h) - 1) ∧
          Module.finrank ℂ Imc = Fintype.card G ^ (2 * (w + h) - 1) ∧
          Module.finrank ℂ Lanc = Fintype.card G ^ (2 * (w + h)) ∧
          Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc := by
  classical
  dsimp only; let v₀ : ORV w h := (⟨0, NeZero.pos w⟩, ⟨0, NeZero.pos h⟩)
  let tile := openRectTilingEquiv w h; let ι := regularFourLegSurplusAncillaEmb (hb v₀)
  choose c hc ha_gram using fun p ↦ (ha p).exists_regularSiteGram
  choose d hd hb_gram using fun v ↦ (hb v).exists_regularSiteGram
  obtain ⟨Wa, Wb, Uhom, hWa, hWb, hUhom⟩ :=
    exists_depthOneHetSetup hc ha_gram hd hb_gram (hd v₀) (hb_gram v₀) ι
  let Uloc := conjLocalBlockUnitary tile Uhom Wa Wb
  let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
  have hortho : Orthonormal ℂ (openRectEmbeddedAncillaState w h (G := G) ι) :=
    orthonormal_iff_ite.mpr fun δ₁ δ₂ ↦ by
      rw [openRectEmbeddedAncillaState, multRegOpenNetEmbeddedAncilla_inner]
      refine if_congr ⟨fun h ↦ funext fun b ↦ congrArg Prod.fst (congrFun h b),
        fun h ↦ h ▸ rfl⟩ rfl rfl
  have hRpos := twoByTwoInhomogeneousScale_pos (G := G) (3 * w * h - w - h) c d hc hd
  have hV : Fintype.card (ORV w h) = w * h := by simp
  have hE : Fintype.card (OpenRectInteriorBond w h) = 2 * w * h - w - h := by
    have hw := NeZero.pos w; have hh := NeZero.pos h; have hle : w + h ≤ 2 * w * h := by
        nlinarith only [hw, hh]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    zify [hw, hh, show w ≤ 2 * w * h by omega, show h ≤ 2 * w * h - w by omega]; ring
  have hVE : Fintype.card (ORV w h) + (2 * w * h - w - h) = 3 * w * h - w - h := by
    have := NeZero.pos w; have := NeZero.pos h; have : w + h ≤ 2 * (w * h) := by nlinarith
    rw [hV, mul_assoc 2, mul_assoc 3]; omega
  have hstep (β : ORB w h → G × G) :=
    depthOne_het_step (G := G) tile hc hd (hd v₀) Wa Wb Uhom (2 * w * h - w - h) _ hVE
      (onSiteUnitary_openNetStateHet _ _ a (b v₀) Wa _ hWa
        (splitPair (openRectFineBoundaryEquiv w h) β))
      (onSiteUnitary_openNetStateHet _ _ b (b v₀) Wb _ hWb (Prod.fst ∘ β)) (by
        have h0 := multRegOpenRect_renorm (w := w) (h := h) (multRegOneSite (b v₀))
          (multRegOneEmb ι) (d v₀) Uhom hUhom (fun e ↦ (((β e).1, 0), ((β e).2, 0)))
        have hsplit : multRegSplitBoundary (openRectFineBoundaryEquiv w h)
            (fun e ↦ (((β e).1, (0 : Fin 1)), ((β e).2, (0 : Fin 1)))) =
            fun b ↦ (splitPair (openRectFineBoundaryEquiv w h) β b, (0 : Fin 1)) :=
          funext fun b ↦ by dsimp [multRegSplitBoundary, splitPair]; split_ifs <;> rfl
        rw [hsplit] at h0
        simpa only [multRegOpenNetScale, Nat.cast_one, one_pow, mul_one, hE,
          multRegBoundarySurplus, Function.comp_def] using h0)
  have hmap : Submodule.map Uren.toLinearMap (openRectBoundaryImageHet (w * 2) (h * 2) a) =
      physicalSubspaceProduct (openRectBoundaryImageHet w h b)
        (Submodule.span ℂ (Set.range (openRectEmbeddedAncillaState w h (G := G) ι))) := by
    rw [openRectBoundaryImageHet, ← range_splitPair (openRectFineBoundaryEquiv w h)]
    exact openNet_subspace_map_one _ _ _ _ hRpos hstep
  exact ⟨c, hc, d, hd, ι, Uloc, hortho,
    fun β ↦ renorm_fwd_inv_norm _ _ _ _ hRpos (hortho.1 _) (hstep β),
    openNet_linComb Uren hRpos hstep, hmap, ⟨submoduleIsometryEquiv _ _ _ hmap, fun _ ↦ rfl⟩,
    by simpa [show 2 * (w * 2 + h * 2) = 4 * (w + h) by omega] using
      finrank_openRectBoundaryImageHet (w * 2) (h * 2) a ha,
    finrank_openRectBoundaryImageHet w h b hb,
    by rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fun]; congr 1
       simp only [Fintype.card_sum, Fintype.card_fin]; omega,
    by rw [(submoduleIsometryEquiv _ _ _ hmap).toLinearEquiv.finrank_eq,
      finrank_physicalSubspaceProduct]⟩

/-- Site-dependent twisted-cylinder regular PEPS state on `w × h` (`w, h ≥ 1`, twist `g`). -/
def cylRegularStateHet (w h : ℕ) [NeZero w] [NeZero h]
    (a : CV w h → (Fin 4 → G) → P → ℂ) (g : G) (β : CB w → G) : EuclideanSpace ℂ (CV w h → P) :=
  openNetStateHet (cylLegEquiv w h) (cylTwist w h g) a β

/-- Site-dependent fine twisted-cylinder state on `(2w) × (2h)` (`w, h ≥ 1`). SCP10, Obs. 6.6. -/
def cylFineStateHet (w h : ℕ) [NeZero w] [NeZero h]
    (a : CV (w * 2) (h * 2) → (Fin 4 → G) → P → ℂ) (g : G) (β : CB w → G × G) :
    EuclideanSpace ℂ (CV (w * 2) (h * 2) → P) :=
  cylRegularStateHet (w * 2) (h * 2) a g (splitPair (cylFineBoundaryEquiv w) β)

/-- Boundary-to-bulk physical image of a site-dependent `w × h` twisted-cylinder regular PEPS. -/
def cylBoundaryImageHet (w h : ℕ) [NeZero w] [NeZero h] (a : CV w h → (Fin 4 → G) → P → ℂ)
    (g : G) : Submodule ℂ (EuclideanSpace ℂ (CV w h → P)) :=
  Submodule.span ℂ (Set.range (cylRegularStateHet w h a g))

/-- Non-abelian twisted-cylinder dimension law `dim Im(Ψ^{cyl}(a, g)) · |Z_G(g)| = |G|^{2w}`
for any site-dependent regular `G`-isometric PEPS (`w, h ≥ 1`, arbitrary `g ∈ G`). SCP10. -/
theorem finrank_cylBoundaryImageHet_mul_centralizer [Fintype P] (w h : ℕ) [NeZero w] [NeZero h]
    (a : CV w h → (Fin 4 → G) → P → ℂ) (ha : ∀ v, RegIso (a v)) (g : G) :
    Module.finrank ℂ (cylBoundaryImageHet w h a g) *
        Nat.card (Subgroup.centralizer ({g} : Set G)) = Fintype.card G ^ (2 * w) := by
  let v₀ : CV w h := ((0 : ZMod w), ⟨0, NeZero.pos h⟩)
  rw [show Module.finrank ℂ (cylBoundaryImageHet w h a g) = _ from
      finrank_span_openNetStateHet_eq (cylLegEquiv w h) (cylTwist w h g) a ha v₀,
    show Submodule.span ℂ (Set.range (multRegOpenNetState (cylLegEquiv w h) (cylTwist w h g)
        (multRegOneSite (a v₀)))) =
      multRegCylBoundaryImage w h (multRegOneSite (a v₀)) g by
        unfold multRegCylBoundaryImage; congr!]
  simpa only [mul_one] using
    finrank_multRegCylBoundaryImage_mul_centralizer w h (multRegOneSite (a v₀))
      (isGIsometric_multRegOneSite (ha v₀)) g

/-- **Inhomogeneous twisted-cylinder `(2w) × (2h)` depth-1 unitary (`w, h ≥ 1`):**
maps `Im Ψ_f^{cyl}(a, g)` isometrically onto `Im Ψ_c^{cyl}(b, g) ⊗ L_anc^{cyl}` (`∀ g ∈ G`),
with `dim Im(Ψ_c^{cyl}(b, g)) · |Z_G(g)| = |G|^{2w}`. SCP10, Obs. 6.5–6.6, Thm. 6.9. -/
theorem exists_regularTwoByTwoInhomogeneousUnitary_cylinder [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : CV (w * 2) (h * 2) → (Fin 4 → G) → P → ℂ)
    (ha : ∀ p, RegIso (a p)) (b : CV w h → (Fin 4 → G) → P → ℂ) (hb : ∀ v, RegIso (b v)) :
    ∃ c : CV (w * 2) (h * 2) → ℝ, (∀ p, 0 < c p) ∧ ∃ d : CV w h → ℝ, (∀ v, 0 < d v) ∧
      ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P), ∃ Uloc : CV w h → UG4,
        let Uren := twoByTwoDepthOneRenormUnitary (cylTilingEquiv w h) Uloc
        let Ω := cylEmbeddedAncillaState w h (G := G) ι
        let Lanc := Submodule.span ℂ (Set.range Ω)
        let R := twoByTwoInhomogeneousScale G (3 * w * h - w) c d
        Orthonormal ℂ Ω ∧ Module.finrank ℂ Lanc = Fintype.card G ^ (2 * w) ∧
          (∀ g : G,
            let Imf := cylBoundaryImageHet (w * 2) (h * 2) a g
            let Imc := cylBoundaryImageHet w h b g
            (∀ β : CB w → G × G,
              let ψf := cylFineStateHet w h a g β; let δ := fun e ↦ (β e).1⁻¹ * (β e).2
              let ψc := cylRegularStateHet w h b g (Prod.fst ∘ β)
              Uren ψf = (R : ℂ) • physicalStateProduct ψc (Ω δ) ∧
                Uren.symm (physicalStateProduct ψc (Ω δ)) = (R : ℂ)⁻¹ • ψf ∧
                Uren ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ)) ∧
            (∀ z : (CB w → G × G) → ℂ,
              let x := ∑ β, z β • cylFineStateHet w h a g β
              let y := ∑ β, z β • physicalStateProduct (cylRegularStateHet w h b g (Prod.fst ∘ β))
                (Ω fun e ↦ (β e).1⁻¹ * (β e).2)
              Uren x = (R : ℂ) • y ∧ Uren.symm y = (R : ℂ)⁻¹ • x ∧
                Uren ((‖x‖ : ℂ)⁻¹ • x) = (‖y‖ : ℂ)⁻¹ • y) ∧
            Submodule.map Uren.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
            (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc, ∀ x : Imf, (Φ x).val = Uren x.val) ∧
            Module.finrank ℂ Imc * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              Fintype.card G ^ (2 * w) ∧
            Module.finrank ℂ Imf * Nat.card (Subgroup.centralizer ({g} : Set G)) =
              Fintype.card G ^ (4 * w) ∧
            Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc) := by
  classical
  dsimp only; let v₀ : CV w h := ((0 : ZMod w), ⟨0, NeZero.pos h⟩)
  let tile := cylTilingEquiv w h; let ι := regularFourLegSurplusAncillaEmb (hb v₀)
  choose c hc ha_gram using fun p ↦ (ha p).exists_regularSiteGram
  choose d hd hb_gram using fun v ↦ (hb v).exists_regularSiteGram
  obtain ⟨Wa, Wb, Uhom, hWa, hWb, hUhom⟩ :=
    exists_depthOneHetSetup hc ha_gram hd hb_gram (hd v₀) (hb_gram v₀) ι
  let Uloc := conjLocalBlockUnitary tile Uhom Wa Wb
  let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
  have hortho : Orthonormal ℂ (cylEmbeddedAncillaState w h (G := G) ι) :=
    orthonormal_iff_ite.mpr fun δ₁ δ₂ ↦ by
      rw [cylEmbeddedAncillaState, multRegOpenNetEmbeddedAncilla_inner]
      refine if_congr ⟨fun h ↦ funext fun b ↦ congrArg Prod.fst (congrFun h b),
        fun h ↦ h ▸ rfl⟩ rfl rfl
  have hRpos := twoByTwoInhomogeneousScale_pos (G := G) (3 * w * h - w) c d hc hd
  have hV : Fintype.card (CV w h) = w * h := by simp [ZMod.card]
  have hE : Fintype.card (CylInteriorBond w h) = 2 * w * h - w := by
    have hh := NeZero.pos h; have hle : w ≤ 2 * w * h := by nlinarith only [hh]
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    zify [hh, hle]; ring
  have hVE : Fintype.card (CV w h) + (2 * w * h - w) = 3 * w * h - w := by
    have := NeZero.pos w; have := NeZero.pos h; have : w ≤ 2 * (w * h) := by nlinarith only [this]
    rw [hV, mul_assoc 2, mul_assoc 3]; omega
  refine ⟨c, hc, d, hd, ι, Uloc, hortho,
    by rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fun]; congr 1
       simp only [Fintype.card_sum, ZMod.card]; omega, fun g ↦ ?_⟩
  have hstep (β : CB w → G × G) :=
    depthOne_het_step (G := G) tile hc hd (hd v₀) Wa Wb Uhom (2 * w * h - w) _ hVE
      (onSiteUnitary_openNetStateHet _ _ a (b v₀) Wa _ hWa (splitPair (cylFineBoundaryEquiv w) β))
      (onSiteUnitary_openNetStateHet _ _ b (b v₀) Wb _ hWb (Prod.fst ∘ β)) (by
        have h0 := multRegCyl_renorm (w := w) (h := h) (multRegOneSite (b v₀))
          (multRegOneEmb ι) (d v₀) Uhom hUhom g (fun e ↦ (((β e).1, 0), ((β e).2, 0)))
        have hsplit : multRegSplitBoundary (cylFineBoundaryEquiv w)
            (fun e ↦ (((β e).1, (0 : Fin 1)), ((β e).2, (0 : Fin 1)))) =
            fun b ↦ (splitPair (cylFineBoundaryEquiv w) β b, (0 : Fin 1)) := funext fun b ↦ by
          dsimp [multRegSplitBoundary, splitPair]; split_ifs <;> rfl
        rw [hsplit] at h0
        simpa only [multRegOpenNetScale, Nat.cast_one, one_pow, mul_one, hE,
          multRegBoundarySurplus, Function.comp_def] using h0)
  have hmap : Submodule.map Uren.toLinearMap (cylBoundaryImageHet (w * 2) (h * 2) a g) =
      physicalSubspaceProduct (cylBoundaryImageHet w h b g)
        (Submodule.span ℂ (Set.range (cylEmbeddedAncillaState w h (G := G) ι))) := by
    rw [cylBoundaryImageHet, ← range_splitPair (cylFineBoundaryEquiv w)]
    exact openNet_subspace_map_one _ _ _ _ hRpos hstep
  exact ⟨fun β ↦ renorm_fwd_inv_norm _ _ _ _ hRpos (hortho.1 _) (hstep β),
    openNet_linComb Uren hRpos hstep, hmap, ⟨submoduleIsometryEquiv _ _ _ hmap, fun _ ↦ rfl⟩,
    finrank_cylBoundaryImageHet_mul_centralizer w h b hb g,
    by simpa [show 2 * (w * 2) = 4 * w by omega] using
      finrank_cylBoundaryImageHet_mul_centralizer (w * 2) (h * 2) a ha g,
    by rw [(submoduleIsometryEquiv _ _ _ hmap).toLinearEquiv.finrank_eq,
      finrank_physicalSubspaceProduct]⟩
end InhomogeneousOpenAndCylinder

/-! ### Disordered-to-fixed-point ground-sector equivalence (`w, h ≥ 2`) -/
section DisorderedToFixedPointGroundSector
variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "PR" => torusLabelledPlaquetteRegion
local notation "RP" => RegionPhysicalConfig (d := d)

/-- Commuting-closure subspace `{Ψ(a; g, h) : g h = h g}` for site-dependent torus PEPS `a`. -/
def torusCommutingClosureSubspaceHet {w h : ℕ} [NeZero w] [NeZero h] {P : Type*}
    (a : TorusVertex w h → (Fin 4 → G) → P → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (TorusVertex w h → P)) :=
  Submodule.span ℂ (Set.range fun p : {p : G × G // Commute p.1 p.2} ↦
    torusGClosureHet a p.val.1 p.val.2)

/-- **Disordered-to-fixed-point ground-sector equivalence (`width, height ≥ 2`):**
setting `b v = a₀` conjugates the commuting-closure subspace of any site-dependent regular
`G`-isometric PEPS `a` on `(2w) × (2h)` onto `(ker H_c(a₀)) ⊗ ℂ Ω_anc` with
`M Π_f M† = Π_c(a₀) ⊗ |Ω_anc⟩⟨Ω_anc|`.
Generalizes SCP10 Thms. 5.7, 5.9 (stated for a single homogeneous tensor) via the per-site
unitary equivalence of Obs. 6.6; see
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`. -/
theorem exists_regularTwoByTwoDisorderedToFixedPoint_groundSector
    (a : FV → (Fin 4 → G) → Fin d → ℂ) (ha : ∀ p, RegIso (a p))
    (a₀ : (Fin 4 → G) → Fin d → ℂ) (ha₀ : RegIso a₀)
    (Pc : (q : TV) → Matrix (RP (PR q)) (RP (PR q)) ℂ)
    (hPc : ∀ q, IsTorusLabelledPlaquetteParent (fun t r d' l ↦ a₀ ![t, r, d', l]) q (Pc q)) :
    let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
    let Gf := torusCommutingClosureSubspaceHet a; let Gc := (Matrix.toEuclideanLin Hc).ker
    ∃ c : FV → ℝ, (∀ p, 0 < c p) ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∃ ι : (Fin 4 → G) ↪ (Fin 3 → Fin d), ∃ Uloc : TV → Matrix.unitaryGroup (Fin 4 → Fin d) ℂ,
        let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
        let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
        let M := twoByTwoDepthOneRenormMatrix tile Uloc
        let Ω := twoByTwoEmbeddedBellState (width := width) (height := height) ι
        let R := twoByTwoInhomogeneousScale G (3 * (width * height)) c (fun _ : TV ↦ d₀)
        let projF := Gf.starProjectionMatrix
        let projC := Gc.starProjectionMatrix
        M.IsUnitaryBetween ∧ ‖Ω‖ = 1 ∧
          Submodule.map Uren.toLinearMap Gf = Submodule.map (physicalStateProductRight Ω) Gc ∧
          M * projF * Mᴴ =
            Matrix.kroneckerMap (· * ·) projC (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ∧
          Module.finrank ℂ Gf = Module.finrank ℂ Gc ∧
          Module.finrank ℂ Gf = Nat.card (CommutingPairConjugacyClass G) ∧
          (∀ g h : G, (torusGClosureHet a g h ∈ Gf ↔ Commute g h) ∧
            (torusGClosureHet (fun _ : TV ↦ a₀) g h ∈ Gc ↔ Commute g h)) ∧
          ∃ Φ : Gf ≃ₗᵢ[ℂ] Gc, (∀ x : Gf, Uren x.val = physicalStateProduct (Φ x).val Ω) ∧
            ∀ z : G × G → ℂ, (∀ g h, ¬ Commute g h → z (g, h) = 0) →
              let x := ∑ p : G × G, z p • torusGClosureHet a p.1 p.2
              let y := ∑ p : G × G, z p • torusGClosureHet (fun _ : TV ↦ a₀) p.1 p.2
              x ∈ Gf ∧ y ∈ Gc ∧ (x ≠ 0 ↔ y ≠ 0) ∧
                ∀ (hx : x ∈ Gf), (Φ ⟨x, hx⟩).val = (R : ℂ) • y ∧
                  (Φ ⟨(‖x‖ : ℂ)⁻¹ • x, Gf.smul_mem _ hx⟩).val = (‖y‖ : ℂ)⁻¹ • y := by
  classical
  dsimp only; let Hc := (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR Pc).hamiltonian
  let Gf := torusCommutingClosureSubspaceHet a; let Gc := (Matrix.toEuclideanLin Hc).ker
  let tile := kitaevPeriodicTilingEquiv (width := width) (height := height)
  let ι := regularFourLegSurplusAncillaEmb ha₀
  choose c hc ha_gram using fun p ↦ (ha p).exists_regularSiteGram
  obtain ⟨d₀, hd₀, ha₀_gram⟩ := ha₀.exists_regularSiteGram
  obtain ⟨Uloc, hcl⟩ := exists_torusHetUnitary_of_gram hc ha_gram (fun _ : TV ↦ hd₀)
    (fun _ : TV ↦ ha₀_gram) hd₀ ha₀_gram ι
  let Uren := twoByTwoDepthOneRenormUnitary tile Uloc
  let M := twoByTwoDepthOneRenormMatrix tile Uloc
  let Ω := twoByTwoEmbeddedBellState (width := width) (height := height) ι
  let R := twoByTwoInhomogeneousScale G (3 * (width * height)) c (fun _ : TV ↦ d₀)
  have hω := norm_twoByTwoEmbeddedBellState (width := width) (height := height) ι
  have hRpos : 0 < R := twoByTwoInhomogeneousScale_pos _ _ _ hc (fun _ ↦ hd₀)
  have ha₀Inj := ha₀.torusLegRep_of_regularFourLeg.toIsGInjective
  have hker := ker_toEuclideanLin_eq_ker_mulVecLin Hc
  have hGc_span : Gc = torusCommutingClosureSubspaceHet (fun _ : TV ↦ a₀) := by
    rw [show Gc = _ from hker,
      ha₀Inj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan Pc hPc,
      Submodule.map_span, ← Set.range_comp]; rfl
  have hiff_c (g h : G) : torusGClosureHet (fun _ : TV ↦ a₀) g h ∈ Gc ↔ Commute g h :=
    ⟨fun h0 ↦ (ha₀Inj.torusLabelledPlaquetteHamiltonian_commutingClosure_iff Pc hPc g h).mp
      (congrArg WithLp.ofLp h0), fun hc ↦ congrArg (WithLp.toLp 2)
        ((ha₀Inj.torusLabelledPlaquetteHamiltonian_commutingClosure_iff Pc hPc g h).mpr hc)⟩
  have hmap : Submodule.map Uren.toLinearMap Gf =
      Submodule.map (physicalStateProductRight Ω) Gc := by
    rw [show Gc = _ from hGc_span]; unfold Gf torusCommutingClosureSubspaceHet
    rw [Submodule.map_span (physicalStateProductRight Ω), ← Set.range_comp]
    exact map_span_range_eq_of_smul Uren.toLinearMap (r := (R : ℂ))
      (Complex.ofReal_ne_zero.mpr hRpos.ne') fun p ↦ hcl p.val.1 p.val.2
  have hM_lin : Matrix.toEuclideanLin M = Uren.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hproj : M * Gf.starProjectionMatrix * Mᴴ =
      Matrix.kroneckerMap (· * ·) (Gc.starProjectionMatrix)
        (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) := by
    rw [← toMatrix_starProjection_map_physicalStateProductRight Gc Ω hω]
    apply Matrix.toEuclideanLin.injective
    rw [Submodule.toEuclideanLin_starProjectionMatrix]; ext1 y
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hM_lin,
      toEuclideanLin_conjTranspose_of_isometryEquiv Uren M hM_lin,
      Submodule.toEuclideanLin_starProjectionMatrix]
    exact (Uren.toLinearIsometry.map_starProjection Gf (Uren.symm y)).trans <| by
      change (Submodule.map Uren.toLinearMap Gf).starProjection (Uren (Uren.symm y)) = _
      rw [Uren.apply_symm_apply]; exact congrArg (fun K : Submodule ℂ _ ↦ K.starProjection y) hmap
  let J := (physicalStateProductRightIsometry (ι := TV → Fin d) Ω hω).comp Gc.subtypeₗᵢ
  have hJ : LinearMap.range J.toLinearMap = Submodule.map (physicalStateProductRight Ω) Gc := by
    ext z; exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩
  let Φ : Gf ≃ₗᵢ[ℂ] Gc := ((submoduleIsometryEquiv Uren Gf _ hmap).trans
    (LinearIsometryEquiv.ofEq _ _ hJ.symm)).trans J.equivRange.symm
  have hΦ (x : Gf) : Uren x.val = physicalStateProduct (Φ x).val Ω :=
    (congrArg Subtype.val (LinearIsometryEquiv.apply_symm_apply J.equivRange
      (LinearIsometryEquiv.ofEq _ _ hJ.symm (submoduleIsometryEquiv Uren Gf _ hmap x)))).symm
  have hinjR := (physicalStateProductRightIsometry (ι := TV → Fin d) Ω hω).injective
  refine ⟨c, hc, d₀, hd₀, ι, Uloc, twoByTwoDepthOneRenormMatrix_isUnitaryBetween tile Uloc,
    hω, hmap, hproj, Φ.toLinearEquiv.finrank_eq, Φ.toLinearEquiv.finrank_eq.trans (by
      rw [show Gc = _ from hker, LinearEquiv.finrank_map_eq]
      exact ha₀Inj.finrank_torusLabelledPlaquetteParentKernel Pc hPc),
    fun g h ↦ ⟨?_, hiff_c g h⟩, Φ, hΦ, fun z hz ↦ ?_⟩
  · rw [← hiff_c g h]; refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · have h1 := Gc.smul_mem (R : ℂ)⁻¹ (Φ ⟨_, hx⟩).property
      rw [hinjR ((hΦ ⟨_, hx⟩).symm.trans ((hcl g h).trans
        (physicalStateProduct_smul_left _ _ _).symm)), smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul] at h1; exact h1
    · exact Uren.injective (show Uren (Φ.symm ⟨(R : ℂ) • torusGClosureHet (fun _ : TV ↦ a₀) g h,
        Gc.smul_mem _ hy⟩).val = Uren (torusGClosureHet a g h) by
          rw [hΦ, Φ.apply_symm_apply, physicalStateProduct_smul_left, hcl g h]) ▸
            (Φ.symm _).property
  · obtain ⟨hcoh, hiff, hcnorm⟩ := LinearIsometry.coherent_physicalStateProduct
      Uren.toLinearIsometry (fun p : G × G ↦ torusGClosureHet a p.1 p.2)
      (fun p : G × G ↦ torusGClosureHet (fun _ : TV ↦ a₀) p.1 p.2) Ω hRpos hω
      (fun p ↦ hcl p.1 p.2) z
    have hmem {w h : ℕ} [NeZero w] [NeZero h] (t : TorusVertex w h → (Fin 4 → G) → Fin d → ℂ) :
        (∑ p : G × G, z p • torusGClosureHet t p.1 p.2) ∈ torusCommutingClosureSubspaceHet t :=
      Submodule.sum_mem _ fun p _ ↦ by
        by_cases hp : Commute p.1 p.2
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
        · rw [hz p.1 p.2 hp, zero_smul]; exact Submodule.zero_mem _
    exact ⟨hmem a, show _ ∈ Gc from hGc_span ▸ hmem (fun _ : TV ↦ a₀), hiff, fun hx ↦
      ⟨hinjR ((hΦ ⟨_, hx⟩).symm.trans (by
        rw [show Uren _ = (R : ℂ) • physicalStateProduct _ Ω from hcoh]
        exact (physicalStateProduct_smul_left _ _ _).symm)),
       hinjR ((hΦ ⟨_, Gf.smul_mem _ hx⟩).symm.trans hcnorm)⟩⟩
end DisorderedToFixedPointGroundSector
end TNLean.PEPS
