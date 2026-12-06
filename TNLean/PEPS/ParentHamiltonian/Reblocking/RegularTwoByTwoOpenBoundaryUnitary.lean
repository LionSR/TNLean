/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoAmbientUnitary

/-!
# Open-boundary `(2w) × (2h)` ambient unitary renormalization for regular PEPS

Using the exact same local block unitary `Uloc ∈ Matrix.unitaryGroup (Fin 4 → P) ℂ` and surplus
embedding `ι : (Fin 4 → G) ↪ (Fin 3 → P)` from `exists_localTwoByTwoAmbientUnitary`, this module
establishes:
1. Physical subspace tensor products (`physicalSubspaceProduct`, `finrank_physicalSubspaceProduct`)
   and a general open four-valent network formalism (`openNetState`, `openNetRenormUnitary`,
   `openNetEmbeddedAncilla`, `openNetRenormUnitary_blocked`, `openNet_subgroup_gram_dim`,
   `openNet_subspace_map`), imported by `RegularTwoByTwoCylinderUnitary`.
2. Open-boundary `(2w) × (2h)` rectangle renormalization (`w, h ≥ 1`): `⨂_v Uloc` maps every
   `Ψ_f^{open}(β)` onto `Ψ_c^{open}(Prod.fst ∘ β) ⊗ Ω(δ)` with `G`-invariant
   `δ e = (β e).1⁻¹ * (β e).2`, mapping `Im(Ψ_f^{open})` isometrically onto
   `Im(Ψ_c^{open}) ⊗ span{Ω(δ)}` with `|G|^{4(w+h)-1} = |G|^{2(w+h)-1} · |G|^{2(w+h)}`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Observations 6.5–6.6 and
Theorem 6.9, `Papers/1001.3807/paper_v3.tex`, lines 1818–1915 and 2027–2076.
**Scope restriction (regular homogeneous fixed point):** regular finite-group four-leg tensors
on periodic tori, open rectangles, and twisted cylinders (`RegularTwoByTwoCylinderUnitary.lean`);
nonregular representations, approximate schemes, and excited-spectrum parent-Hamiltonian operator
equality remain outside scope. See `docs/paper-gaps/scp10_two_by_two_regular_fixed_point.tex` and
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace TNLean.PEPS

/-! ### Tensor product of physical subspaces -/

section PhysicalSubspaceProduct
variable {ι κ : Type*}

/-- Tensor product of two physical subspaces inside `EuclideanSpace ℂ (ι × κ)`. SCP10, 6.5–6.6. -/
def physicalSubspaceProduct (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (L : Submodule ℂ (EuclideanSpace ℂ κ)) : Submodule ℂ (EuclideanSpace ℂ (ι × κ)) :=
  Submodule.span ℂ {z | ∃ ψ ∈ K, ∃ ω ∈ L, z = physicalStateProduct ψ ω}

private theorem physicalStateProduct_inner [Fintype ι] [Fintype κ]
    (ψ₁ ψ₂ : EuclideanSpace ℂ ι) (ω₁ ω₂ : EuclideanSpace ℂ κ) :
    ⟪physicalStateProduct ψ₁ ω₁, physicalStateProduct ψ₂ ω₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ * ⟪ω₁, ω₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    physicalStateProduct, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tensor product of two spanned subspaces is spanned by products of generators. SCP10, 6.5–6.6. -/
theorem physicalSubspaceProduct_span_range {α β : Type*}
    (f : α → EuclideanSpace ℂ ι) (g : β → EuclideanSpace ℂ κ) :
    physicalSubspaceProduct (Submodule.span ℂ (Set.range f)) (Submodule.span ℂ (Set.range g)) =
      Submodule.span ℂ (Set.range fun p : α × β ↦ physicalStateProduct (f p.1) (g p.2)) := by
  let S := Submodule.span ℂ (Set.range fun p : α × β ↦ physicalStateProduct (f p.1) (g p.2))
  let B : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ (ι × κ) :=
    LinearMap.mk₂ ℂ physicalStateProduct
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
      (fun _ _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ by simp [physicalStateProduct]; ring)
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨ψ, hψ, ω, hω, h⟩ ↦ h ▸ ?_)
    (Submodule.span_le.mpr fun _ ⟨⟨a, b⟩, h⟩ ↦ h ▸ Submodule.subset_span
      ⟨f a, Submodule.subset_span ⟨a, rfl⟩, g b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩)
  refine Submodule.span_induction (p := fun x _ ↦ B x ω ∈ S) ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [S.add_mem h₁ h₂])
    (fun c _ _ hx ↦ by simp [S.smul_mem c hx]) hψ
  rintro _ ⟨a, rfl⟩
  exact Submodule.span_induction (p := fun y _ ↦ B (f a) y ∈ S)
    (by rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨(a, b), rfl⟩) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [S.add_mem h₁ h₂])
    (fun c _ _ hy ↦ by simp [S.smul_mem c hy]) hω

/-- `finrank (physicalSubspaceProduct K L) = finrank K * finrank L`. Source: SCP10, Obs. 6.5–6.6. -/
theorem finrank_physicalSubspaceProduct [Finite ι] [Finite κ]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (L : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Module.finrank ℂ (physicalSubspaceProduct K L) = Module.finrank ℂ K * Module.finrank ℂ L := by
  classical
  have : Fintype ι := Fintype.ofFinite ι; have : Fintype κ := Fintype.ofFinite κ
  let bK := stdOrthonormalBasis ℂ K; let bL := stdOrthonormalBasis ℂ L
  let v : Fin (Module.finrank ℂ K) × Fin (Module.finrank ℂ L) → EuclideanSpace ℂ (ι × κ) :=
    fun p ↦ physicalStateProduct (bK p.1).val (bL p.2).val
  have hortho : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun p q ↦ by
    rw [physicalStateProduct_inner]
    change ⟪bK p.1, bK q.1⟫_ℂ * ⟪bL p.2, bL q.2⟫_ℂ = _
    rw [orthonormal_iff_ite.mp bK.orthonormal p.1 q.1,
      orthonormal_iff_ite.mp bL.orthonormal p.2 q.2]
    simp [Prod.ext_iff]; split_ifs <;> simp_all
  have hspan : physicalSubspaceProduct K L = Submodule.span ℂ (Set.range v) := by
    conv_lhs =>
      rw [← (by simpa [Submodule.map_span, ← Set.range_comp] using
            congrArg (Submodule.map K.subtype) bK.toBasis.span_eq :
            Submodule.span ℂ (Set.range (Subtype.val ∘ (bK : _ → K))) = K),
          ← (by simpa [Submodule.map_span, ← Set.range_comp] using
            congrArg (Submodule.map L.subtype) bL.toBasis.span_eq :
            Submodule.span ℂ (Set.range (Subtype.val ∘ (bL : _ → L))) = L)]
    exact physicalSubspaceProduct_span_range (Subtype.val ∘ bK) (Subtype.val ∘ bL)
  rw [hspan, finrank_span_eq_card hortho.linearIndependent, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

end PhysicalSubspaceProduct

/-! ### Open four-valent network formalism -/

section OpenFourValentNetwork
variable {G P V FV E FE B FB : Type*}

/-- Evaluate incident leg labels at `v` from interior bonds `η`, twists `tw`, and boundary `β`. -/
def openLegConfig {X : Type*} [SMul G X] (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (η : E → X) (β : B → X) (v : V) (j : Fin 4) : X :=
  match leg.symm (v, j) with
  | Sum.inl (e, false) => η e
  | Sum.inl (e, true) => tw e • η e
  | Sum.inr b => β b
/-- Open-boundary four-valent regular PEPS state with interior twists `tw` and open boundary `β`. -/
def openNetState [Group G] [Fintype G] [Fintype V] [Fintype E] [DecidableEq E]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (a : (Fin 4 → G) → P → ℂ) (β : B → G) : EuclideanSpace ℂ (V → P) :=
  WithLp.toLp 2 fun σ ↦ ∑ η : E → G, ∏ v : V, a (openLegConfig leg tw η β v) (σ v)
/-- Blocked `2 × 2` open-boundary regular PEPS state on paired interior and boundary bonds. -/
def openNetBlockedState [Group G] [Fintype G] [Fintype V] [Fintype E] [DecidableEq E]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G)
    (a : (Fin 4 → G) → P → ℂ) (β : B → G × G) : EuclideanSpace ℂ (V → Fin 4 → P) :=
  WithLp.toLp 2 fun τ ↦
    ∑ η : E → G × G, ∏ v : V, twoByTwoTensor (fun _ ↦ a) (openLegConfig leg tw η β v) (τ v)
/-- Unit-normalized embedded ancilla state: interior Bell pairs and boundary surplus states `δ`. -/
def openNetEmbeddedAncilla [Group G] [Fintype G] [Fintype V] [Fintype E] [DecidableEq E]
    [DecidableEq P] (leg : (E × Bool) ⊕ B ≃ V × Fin 4)
    (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (δ : B → G) : EuclideanSpace ℂ (V → Fin 3 → P) :=
  WithLp.toLp 2 fun r ↦
    ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card E)⁻¹ *
      ∑ d : E → G, if r = (fun v ↦ ι (openLegConfig leg (fun _ ↦ (1 : G)) d δ v)) then 1 else 0
/-- Global positive renormalization scale `(√(|G| c^3))^{|V|} (√|G|)^{|E|}`. SCP10, Obs. 6.6. -/
def openNetScale (G V E : Type*) [Fintype G] [Fintype V] [Fintype E] (c : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) ^ Fintype.card V *
    Real.sqrt (Fintype.card G : ℝ) ^ Fintype.card E
/-- Physical grouping bijection from fine spins `FV → P` to block spins `V → Fin 4 → P`. SCP10. -/
def openNetPhysEquiv (tile : V × Fin 4 ≃ FV) : (FV → P) ≃ (V → Fin 4 → P) :=
  (tile.arrowCongr (Equiv.refl P)).symm.trans (Equiv.curry V (Fin 4) P)
private def openNetSplitEquiv (tile : V × Fin 4 ≃ FV) : (FV → P) ≃ (V → P) × (V → Fin 3 → P) :=
  ((openNetPhysEquiv (P := P) tile).trans
    (Equiv.piCongrRight fun _ : V ↦ twoByTwoBlockSplitEquiv P)).trans
    (Equiv.arrowProdEquivProdArrow V (fun _ ↦ P) (fun _ ↦ Fin 3 → P))
/-- Depth-1 blockwise ambient matrix `⨂_v Uloc` on fine spins `FV → P`. SCP10, Obs. 6.6. -/
def openNetAmbientMatrix [Fintype V] (tile : V × Fin 4 ≃ FV)
    (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) : Matrix (FV → P) (FV → P) ℂ :=
  Matrix.reindex (openNetPhysEquiv (P := P) tile).symm (openNetPhysEquiv (P := P) tile).symm
    (Matrix.piKronecker fun _ : V ↦ Uloc)

/-- The depth-1 blockwise ambient matrix is unitary. Source: SCP10, Obs. 6.6. -/
theorem openNetAmbientMatrix_mem_unitaryGroup [Fintype P] [DecidableEq P]
    [Fintype V] [Fintype FV] [DecidableEq FV]
    (tile : V × Fin 4 ≃ FV) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    openNetAmbientMatrix (P := P) tile (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) ∈
      Matrix.unitaryGroup (FV → P) ℂ := by
  classical
  have hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)ᴴ * Uloc = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uloc.2
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  rw [Matrix.star_eq_conjTranspose, openNetAmbientMatrix, Matrix.conjTranspose_reindex,
    ← Matrix.reindex_mul, Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [hU, Matrix.piKronecker_one]; ext σ τ; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Depth-1 ambient unitary renormalization from `FV → P` onto `(V → P) × (V → Fin 3 → P)`. -/
def openNetRenormUnitary [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV)
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((V → P) × (V → Fin 3 → P)) := by
  let M := openNetAmbientMatrix (P := P) tile (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
  have hU := openNetAmbientMatrix_mem_unitaryGroup (P := P) tile Uloc
  have hmul (A B : Matrix (FV → P) (FV → P) ℂ) (h : A * B = 1) (ψ) :
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) = ψ := by
    change (Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B) ψ = ψ
    rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]
  have hL : Mᴴ * M = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let Uamb : EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (FV → P) :=
    { toLinearEquiv := { Matrix.toEuclideanLin M with
        invFun := Matrix.toEuclideanLin Mᴴ, left_inv := hmul Mᴴ M hL
        right_inv := hmul M Mᴴ (by
          simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU) }
      norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖Matrix.toEuclideanLin M ψ‖ ^ 2 = ‖ψ‖ ^ 2
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hmul Mᴴ M hL] }
  exact Uamb.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (openNetSplitEquiv (P := P) tile))

private theorem openNetRenormUnitary_apply [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]
    [Fintype FV] [DecidableEq FV] (tile : V × Fin 4 ≃ FV)
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (ψ : EuclideanSpace ℂ (FV → P)) (p : (V → P) × (V → Fin 3 → P)) :
    openNetRenormUnitary tile Uloc ψ p =
      (Matrix.piKronecker (fun _ : V ↦ (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)) *ᵥ
        (fun τ ↦ ψ ((openNetPhysEquiv (P := P) tile).symm τ)))
        (fun v ↦ Fin.cons (p.1 v) (p.2 v)) := by
  change (openNetAmbientMatrix (P := P) tile (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) *ᵥ ψ.ofLp)
    ((openNetSplitEquiv (P := P) tile).symm p) = _
  simp only [openNetAmbientMatrix, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (openNetPhysEquiv (P := P) tile).symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [show openNetPhysEquiv (P := P) tile ((openNetSplitEquiv (P := P) tile).symm p) =
        fun v ↦ Fin.cons (p.1 v) (p.2 v) from
      funext fun v ↦ by simp [openNetSplitEquiv, twoByTwoBlockSplitEquiv], Equiv.apply_symm_apply]

/-- Exact orthonormality inner product of `openNetEmbeddedAncilla`. Source: SCP10, 6.5–6.6. -/
theorem openNetEmbeddedAncilla_inner [Group G] [Fintype G] [DecidableEq G]
    [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype B] (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (δ₁ δ₂ : B → G) :
    ⟪openNetEmbeddedAncilla leg ι δ₁, openNetEmbeddedAncilla leg ι δ₂⟫_ℂ =
      if δ₁ = δ₂ then 1 else 0 := by
  classical
  let f (d : E → G) (δ : B → G) : V → Fin 3 → P :=
    fun v ↦ ι (openLegConfig leg (fun _ ↦ (1 : G)) d δ v)
  have hfinj (d₁ d₂ : E → G) (δ₁' δ₂' : B → G) (h : f d₁ δ₁' = f d₂ δ₂') :
      d₁ = d₂ ∧ δ₁' = δ₂' :=
    have hleg (v : V) (j : Fin 4) := congrFun (ι.injective (congrFun h v)) j
    ⟨funext fun e ↦ by
        simpa [openLegConfig] using hleg (leg (Sum.inl (e, false))).1 (leg (Sum.inl (e, false))).2,
     funext fun b ↦ by simpa [openLegConfig] using hleg (leg (Sum.inr b)).1 (leg (Sum.inr b)).2⟩
  let s : ℂ := ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card E)⁻¹
  have heq (δ : B → G) :
      openNetEmbeddedAncilla leg ι δ = s • ∑ d : E → G, EuclideanSpace.single (f d δ) (1 : ℂ) :=
    WithLp.ofLp_injective 2 <| funext fun r ↦ by
      simp [openNetEmbeddedAncilla, s, f, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  rw [heq, heq, inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ))]
  have hcard : starRingEnd ℂ s * s = ((Fintype.card G : ℂ) ^ Fintype.card E)⁻¹ := by
    simp only [s, map_inv₀, map_pow, Complex.conj_ofReal, ← mul_inv, ← mul_pow,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [← mul_assoc, hcard]
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    have hcond (d₁ d₂ : E → G) : (f d₁ δ₁ = f d₂ δ₁) ↔ d₁ = d₂ :=
      ⟨fun h ↦ (hfinj d₁ d₂ δ₁ δ₁ h).1, fun h ↦ h ▸ rfl⟩
    simp only [hcond, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, mul_one, Nat.cast_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · rw [Finset.sum_eq_zero fun d₁ _ ↦ Finset.sum_eq_zero fun d₂ _ ↦
      ite_eq_right fun h ↦ (hδ (hfinj d₁ d₂ δ₁ δ₂ h).2).elim, mul_zero,
      ite_eq_right fun h ↦ (hδ h).elim]

/-- Depth-1 ambient unitary renormalization on any open four-valent blocked network. SCP10, 6.6. -/
theorem openNetRenormUnitary_blocked [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    [Fintype V] [DecidableEq V] [Fintype FV] [DecidableEq FV] [Fintype E] [DecidableEq E]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tile : V × Fin 4 ≃ FV) (tw : E → G)
    (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (c : ℝ) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * twoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι)
    (β : B → G × G) (ψf : EuclideanSpace ℂ (FV → P))
    (hψf : ∀ τ, ψf ((openNetPhysEquiv (P := P) tile).symm τ) = openNetBlockedState leg tw a β τ) :
    openNetRenormUnitary tile Uloc ψf =
      (openNetScale G V E c : ℂ) •
        physicalStateProduct (openNetState leg tw a (Prod.fst ∘ β))
          (openNetEmbeddedAncilla leg ι (fun b ↦ (β b).1⁻¹ * (β b).2)) := by
  classical
  let lam := Real.sqrt ((Fintype.card G : ℝ) * c ^ 3)
  let U : Matrix (Fin 4 → P) (Fin 4 → P) ℂ := Uloc
  apply WithLp.ofLp_injective 2; funext ⟨σc, r⟩
  rw [openNetRenormUnitary_apply]; simp_rw [hψf, Matrix.piKronecker_mulVec_apply]
  change ∑ τ : V → Fin 4 → P, (∏ v : V, U (Fin.cons (σc v) (r v)) (τ v)) *
      (∑ η : E → G × G, ∏ v : V, twoByTwoTensor (fun _ ↦ a) (openLegConfig leg tw η β v) (τ v)) = _
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (η : E → G × G) :
      (∑ τ : V → Fin 4 → P, (∏ v : V, U (Fin.cons (σc v) (r v)) (τ v)) *
          ∏ v : V, twoByTwoTensor (fun _ ↦ a) (openLegConfig leg tw η β v) (τ v)) =
        (lam : ℂ) ^ Fintype.card V *
          (∏ v : V, a (fun j ↦ (openLegConfig leg tw η β v j).1) (σc v)) *
          if r = fun v ↦ ι (fun j ↦ (openLegConfig leg tw η β v j).1⁻¹ *
            (openLegConfig leg tw η β v j).2) then 1 else 0 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (v : V) (τv : Fin 4 → P) ↦ U (Fin.cons (σc v) (r v)) τv *
      twoByTwoTensor (fun _ ↦ a) (openLegConfig leg tw η β v) τv).symm]
    simp_rw [show ∀ v, (∑ τv : Fin 4 → P, U (Fin.cons (σc v) (r v)) τv *
        twoByTwoTensor (fun _ ↦ a) (openLegConfig leg tw η β v) τv) =
      (lam : ℂ) * a (fun j ↦ (openLegConfig leg tw η β v j).1) (σc v) *
        if r v = ι (fun j ↦ (openLegConfig leg tw η β v j).1⁻¹ *
          (openLegConfig leg tw η β v j).2) then 1 else 0 from fun v ↦ by
      have hloc := congrFun (congrFun hU (Fin.cons (σc v) (r v))) (openLegConfig leg tw η β v)
      simpa [U, lam, Matrix.mul_apply, twoByTwoBlockMatrix, twoByTwoEmbeddedSurplusMatrix,
        mul_assoc] using hloc,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_boole,
      ← funext_iff]
  let Erel : ((E → G) × (E → G)) ≃ (E → G × G) :=
    { toFun := fun p e ↦ (p.1 e, p.1 e * p.2 e), invFun := fun q ↦ (fun e ↦ (q e).1, fun e ↦
        (q e).1⁻¹ * (q e).2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ funext fun _ ↦ Prod.ext rfl (by simp) }
  simp_rw [hterm]; rw [← Erel.sum_comp, Fintype.sum_prod_type]
  have hfst (aE dE : E → G) (v : V) : (fun j ↦ (openLegConfig leg tw (Erel (aE, dE)) β v j).1) =
      openLegConfig leg tw aE (Prod.fst ∘ β) v := funext fun j ↦ by
    unfold openLegConfig; cases leg.symm (v, j) with
    | inl eb => rcases eb with ⟨_, b⟩; cases b <;> rfl
    | inr _ => rfl
  have hrel (aE dE : E → G) (v : V) :
      (fun j ↦ (openLegConfig leg tw (Erel (aE, dE)) β v j).1⁻¹ *
          (openLegConfig leg tw (Erel (aE, dE)) β v j).2) =
        openLegConfig leg (fun _ ↦ (1 : G)) dE (fun b ↦ (β b).1⁻¹ * (β b).2) v := funext fun j ↦ by
    unfold openLegConfig; cases leg.symm (v, j) with
    | inl eb => rcases eb with ⟨_, b⟩; cases b <;>
        simp [Erel, Prod.smul_def, smul_eq_mul, mul_inv_rev, mul_assoc]
    | inr _ => rfl
  simp_rw [hfst, hrel, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsqrt : (Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card E *
      ((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ Fintype.card E)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))))
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, physicalStateProduct, openNetState,
    openNetEmbeddedAncilla, openNetScale, Complex.ofReal_mul, Complex.ofReal_pow, WithLp.ofLp_toLp,
    lam]
  linear_combination (lam : ℂ) ^ Fintype.card V *
    (∑ aE : E → G, ∏ v : V, a (openLegConfig leg tw aE (Prod.fst ∘ β) v) (σc v)) *
    (∑ dE : E → G, if r = (fun v ↦ ι (openLegConfig leg (fun _ ↦ (1 : G)) dE
      (fun b ↦ (β b).1⁻¹ * (β b).2) v)) then 1 else 0) * hsqrt.symm

/-- Pack coarse paired bonds and four internal block bonds into fine interior bonds. SCP10. -/
def openNetBondPackEquiv (bondEq : (E × Fin 2) ⊕ (V × Fin 4) ≃ FE) (X : Type*) :
    ((E → X × X) × (V → Fin 4 → X)) ≃ (FE → X) :=
  ⟨fun p fe ↦ match bondEq.symm fe with
      | Sum.inl (e, k) => if k = 0 then (p.1 e).1 else (p.1 e).2
      | Sum.inr (v, i) => p.2 v i,
   fun f ↦ (fun e ↦ (f (bondEq (Sum.inl (e, 0))), f (bondEq (Sum.inl (e, 1)))),
     fun v i ↦ f (bondEq (Sum.inr (v, i)))),
   fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ funext fun _ ↦ by simp),
   fun f ↦ funext fun fe ↦ by
     obtain ⟨⟨_, k⟩ | ⟨_, _⟩, rfl⟩ := bondEq.surjective fe
     · fin_cases k <;> simp
     · simp⟩
/-- Generic geometric blocking reduction from a fine-to-coarse bond bijection. SCP10, Obs. 6.6. -/
theorem openNetFine_eq_blocked_of_legs [Group G] [Fintype G]
    [Fintype V] [Fintype FV] [Fintype E] [DecidableEq E] [Fintype FE] [DecidableEq FE]
    (legC : (E × Bool) ⊕ B ≃ V × Fin 4) (legF : (FE × Bool) ⊕ FB ≃ FV × Fin 4)
    (tile : V × Fin 4 ≃ FV) (bondEq : (E × Fin 2) ⊕ (V × Fin 4) ≃ FE)
    (twC : E → G) (twF : FE → G) (a : (Fin 4 → G) → P → ℂ)
    (β : B → G × G) (βf : FB → G) (τ : V → Fin 4 → P)
    (hlegs : ∀ (η : E → G × G) (xint : V → Fin 4 → G) (v : V) (i j : Fin 4),
      openLegConfig legF twF (openNetBondPackEquiv bondEq G (η, xint)) βf (tile (v, i)) j =
        twoByTwoSiteLegs (openLegConfig legC twC η β v) (xint v) i j) :
    openNetState legF twF a βf ((openNetPhysEquiv (P := P) tile).symm τ) =
      openNetBlockedState legC twC a β τ := by
  classical
  change (∑ ηf : FE → G, ∏ p : FV, a (openLegConfig legF twF ηf βf p)
      ((openNetPhysEquiv (P := P) tile).symm τ p)) = _
  rw [← (openNetBondPackEquiv bondEq G).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  change (∑ xint : V → Fin 4 → G, _) = ∏ v : V, ∑ x : Fin 4 → G,
    ∏ i : Fin 4, a (twoByTwoSiteLegs (openLegConfig legC twC η β v) x i) (τ v i)
  rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun xint _ ↦ ?_
  rw [← tile.prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show openLegConfig legF twF (openNetBondPackEquiv bondEq G (η, xint)) βf (tile (v, i)) =
      twoByTwoSiteLegs (openLegConfig legC twC η β v) (xint v) i from funext (hlegs η xint v i)]
  simp [openNetPhysEquiv]

private theorem openNetState_inner [Group G] [Fintype G] [DecidableEq G] [Fintype P]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype B]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G) (a : (Fin 4 → G) → P → ℂ) (c : ℝ)
    (hlocal : ∀ η θ : Fin 4 → G, (∑ s : P, star (a η s) * a θ s) =
      ((c : ℂ) / (Fintype.card G : ℂ)) * ∑ g : G, if η = g • θ then 1 else 0)
    (β₁ β₂ : B → G) :
    ⟪openNetState leg tw a β₁, openNetState leg tw a β₂⟫_ℂ =
      (((c / (Fintype.card G : ℝ)) ^ Fintype.card V *
          (Fintype.card G : ℝ) ^ Fintype.card E : ℝ) : ℂ) *
        ∑ q : V → G,
          if (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 =
                q (leg (Sum.inl (e, true))).1 * tw e) ∧
              (∀ b : B, β₁ b = q (leg (Sum.inr b)).1 * β₂ b) then 1 else 0 := by
  classical
  let Q (q : V → G) : Prop :=
    (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 = q (leg (Sum.inl (e, true))).1 * tw e) ∧
    (∀ b : B, β₁ b = q (leg (Sum.inr b)).1 * β₂ b)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (∑ σ : V → P, star (∑ η₁ : E → G, ∏ v : V, a (openLegConfig leg tw η₁ β₁ v) (σ v)) *
      (∑ η₂ : E → G, ∏ v : V, a (openLegConfig leg tw η₂ β₂ v) (σ v))) = _
  simp_rw [star_sum, star_prod, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := V → P))]
  have hprod (η₁ η₂ : E → G) :
      (∑ σ : V → P, (∏ v : V, star (a (openLegConfig leg tw η₁ β₁ v) (σ v))) *
          ∏ v : V, a (openLegConfig leg tw η₂ β₂ v) (σ v)) =
        ((c : ℂ) / (Fintype.card G : ℂ)) ^ Fintype.card V *
          ∑ q : V → G, if (η₁ = fun e ↦ q (leg (Sum.inl (e, false))).1 * η₂ e) ∧ Q q
            then 1 else 0 := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (v : V) (s : P) ↦
      star (a (openLegConfig leg tw η₁ β₁ v) s) * a (openLegConfig leg tw η₂ β₂ v) s).symm]
    simp_rw [hlocal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.prod_sum, Fintype.prod_boole, funext_iff, Pi.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ if_congr ⟨fun h ↦ ?_, fun ⟨hη, htw, hb⟩ v j ↦ ?_⟩
      rfl rfl
    · have hf (e : E) : η₁ e = q (leg (Sum.inl (e, false))).1 * η₂ e := by
        simpa [openLegConfig] using h (leg (Sum.inl (e, false))).1 (leg (Sum.inl (e, false))).2
      refine ⟨hf, fun e ↦ ?_, fun b ↦ by
        simpa [openLegConfig] using h (leg (Sum.inr b)).1 (leg (Sum.inr b)).2⟩
      have ht : tw e * η₁ e = q (leg (Sum.inl (e, true))).1 * (tw e * η₂ e) := by
        simpa [openLegConfig, smul_eq_mul] using
          h (leg (Sum.inl (e, true))).1 (leg (Sum.inl (e, true))).2
      rw [hf e] at ht; exact mul_right_cancel (by simpa [mul_assoc] using ht)
    · have hleg := Equiv.apply_symm_apply leg (v, j)
      cases hx : leg.symm (v, j) with
      | inl eb =>
        rcases eb with ⟨e, b⟩; have hv : (leg (Sum.inl (e, b))).1 = v := by rw [← hx, hleg]
        cases b
        · simp [openLegConfig, hx, hη, hv]
        · simp only [openLegConfig, hx, smul_eq_mul, hη]; rw [← mul_assoc, htw e, hv, mul_assoc]
      | inr b => simp [openLegConfig, hx, hb b, show (leg (Sum.inr b)).1 = v by rw [← hx, hleg]]
  simp_rw [hprod, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : (∑ η₂ : E → G, ∑ η₁ : E → G, ∑ q : V → G,
        if (η₁ = fun e ↦ q (leg (Sum.inl (e, false))).1 * η₂ e) ∧ Q q then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ) ^ Fintype.card E * ∑ q : V → G, if Q q then 1 else 0 := by
    calc
      _ = ∑ η₂ : E → G, ∑ q : V → G, ∑ η₁ : E → G,
            if (η₁ = fun e ↦ q (leg (Sum.inl (e, false))).1 * η₂ e) ∧ Q q then (1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ _η₂ : E → G, ∑ q : V → G, if Q q then (1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun η₂ _ ↦ Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.sum_eq_single (fun e ↦ q (leg (Sum.inl (e, false))).1 * η₂ e)]
            · simp only [true_and]
            · exact fun _ _ hne ↦ ite_eq_right fun hc ↦ (hne hc.1).elim
            · exact fun h ↦ (h (Finset.mem_univ _)).elim
      _ = _ := by simp
  rw [hsum]; simp only [Q, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_natCast]; ring

/-- Subgroup-orbit Gram and boundary-image dimension theorem for connected open four-valent
regular networks: nonvanishing, `H`-translation invariance, and `dim Im · |H| = |G|^{|B|}`.
Source: SCP10, Observations 6.5–6.6 and Theorem 6.9. -/
theorem openNet_subgroup_gram_dim [Group G] [Fintype G] [Fintype P]
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype B] [Nonempty B]
    (leg : (E × Bool) ⊕ B ≃ V × Fin 4) (tw : E → G) (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a))
    (H : Subgroup G) [Fintype H] (v₀ : V)
    (hconst : ∀ q : V → G,
      (∀ e : E, tw e * q (leg (Sum.inl (e, false))).1 = q (leg (Sum.inl (e, true))).1 * tw e) ↔
        q = (fun _ ↦ q v₀) ∧ q v₀ ∈ H) :
    (∀ β, openNetState leg tw a β ≠ 0) ∧
    (∀ (k : G), k ∈ H → ∀ β : B → G, openNetState leg tw a (k • β) = openNetState leg tw a β) ∧
    Module.finrank ℂ (Submodule.span ℂ (Set.range (openNetState leg tw a))) * Fintype.card H =
      Fintype.card G ^ Fintype.card B := by
  classical
  obtain ⟨c, hc, hlocal⟩ := ha.exists_regularSiteGram
  let α : ℝ := (c / (Fintype.card G : ℝ)) ^ Fintype.card V * (Fintype.card G : ℝ) ^ Fintype.card E
  have hα : 0 < α := mul_pos (pow_pos (div_pos hc (Nat.cast_pos.mpr Fintype.card_pos)) _)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  let v := openNetState leg tw a
  have hgram (β₁ β₂ : B → G) :
      ⟪v β₁, v β₂⟫_ℂ = (α : ℂ) * ∑ k : H, if β₁ = (k : G) • β₂ then 1 else 0 := by
    rw [openNetState_inner _ _ _ c hlocal]; congr 1; simp_rw [hconst]
    let emb : H → (V → G) := fun k _ ↦ (k : G)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (congrFun h v₀)]
      exact Finset.sum_congr rfl fun k _ ↦ if_congr
        ⟨fun ⟨_, hb⟩ ↦ funext fun b ↦ by simpa [emb] using hb b,
         fun hb ↦ ⟨⟨rfl, k.2⟩, fun b ↦ by simpa [emb] using congrFun hb b⟩⟩ rfl rfl
    · exact fun q _ hq ↦ ite_eq_right fun ⟨⟨hcq, hkH⟩, _⟩ ↦
        hq (Finset.mem_image.mpr ⟨⟨q v₀, hkH⟩, Finset.mem_univ _, hcq.symm⟩)
  have hfree (k : H) (β : B → G) : (k : G) • β = β ↔ k = 1 :=
    ⟨fun h ↦ by obtain ⟨b₀⟩ := ‹Nonempty B›; exact Subtype.ext (mul_right_cancel
      (show (k : G) * β b₀ = 1 * β b₀ by simpa using congrFun h b₀)), fun hk ↦ by rw [hk]; simp⟩
  have hnorm (β : B → G) : ⟪v β, v β⟫_ℂ = (α : ℂ) := by
    rw [hgram, Finset.sum_eq_single (1 : H)]
    · simp
    · exact fun k _ hk ↦ ite_eq_right fun heq ↦ (hk ((hfree k β).mp heq.symm)).elim
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hinv (k : H) (β : B → G) : v ((k : G) • β) = v β := by
    have hinner : ⟪v ((k : G) • β), v β⟫_ℂ = (α : ℂ) := by
      rw [hgram, Finset.sum_eq_single k]
      · simp
      · exact fun k' _ hk' ↦ ite_eq_right fun heq ↦ (hk' (inv_mul_eq_one.mp
          ((hfree (k⁻¹ * k') β).mp (by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, ← heq, inv_smul_smul]))).symm
          ).elim
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, hnorm, hnorm, hinner, ← inner_conj_symm (v β), hinner]; simp))
  let s : Setoid (B → G) := ⟨fun β₁ β₂ ↦ ∃ k : H, β₁ = (k : G) • β₂,
    ⟨fun _ ↦ ⟨1, by simp⟩, fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by rw [hk]; simp⟩,
      fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ * k₂, by rw [h₁, h₂, Subgroup.coe_mul, mul_smul]⟩⟩⟩
  let Q := Quotient s; let w : Q → EuclideanSpace ℂ (V → P) := fun q ↦ (Real.sqrt α : ℂ)⁻¹ • v q.out
  have hortho : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun q₁ q₂ ↦ by
    simp only [w, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    by_cases hq : q₁ = q₂
    · subst hq; simp only [hnorm, ↓reduceIte]
      simpa [mul_assoc] using (show ((Real.sqrt α : ℂ)⁻¹ * (Real.sqrt α : ℂ)⁻¹) * (α : ℂ) = 1 by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hα.le,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne')])
    · rw [ite_eq_right fun hc ↦ (hq hc).elim, hgram, Finset.sum_eq_zero, mul_zero, mul_zero,
        mul_zero]
      exact fun k _ ↦ ite_eq_right fun heq ↦ (hq <| by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound ⟨k, heq⟩).elim
  have hspan : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w) :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨β, hβ⟩ ↦ hβ ▸ by
      obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk s β))
      rw [show v β = (Real.sqrt α : ℂ) • w (Quotient.mk s β) by
        simp only [w, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_ne_zero'.mpr hα)), one_smul]
        exact (by rw [hk, hinv] : v (Quotient.mk s β).out = v β).symm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Quotient.mk s β, rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨q, hq⟩ ↦ hq ▸ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨q.out, rfl⟩))
  have hcard : Fintype.card Q * Fintype.card H = Fintype.card G ^ Fintype.card B := by
    let key (β : B → G) : H := (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose⁻¹
    have hkey (β : B → G) : (key β : G) • (Quotient.mk s β).out = β := by
      let k₀ : H := (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose
      have hk₀ : (Quotient.mk s β).out = (k₀ : G) • β :=
        (Quotient.exact (Quotient.out_eq (Quotient.mk s β))).choose_spec
      change (k₀⁻¹ : G) • (Quotient.mk s β).out = β; rw [hk₀, inv_smul_smul]
    let E : Q × H ≃ (B → G) := ⟨fun p ↦ (p.2 : G) • p.1.out, fun β ↦ (Quotient.mk s β, key β),
      fun ⟨q, k⟩ ↦ by
        have hmk : Quotient.mk s ((k : G) • q.out) = q :=
          (Quotient.sound (s := s) ⟨k, rfl⟩).trans (Quotient.out_eq q)
        have hk := hkey ((k : G) • q.out); rw [hmk] at hk
        exact Prod.ext hmk (inv_mul_eq_one.mp ((hfree (k⁻¹ * key ((k : G) • q.out)) q.out).mp
          (by rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hk, inv_smul_smul]))).symm, hkey⟩
    rw [← Fintype.card_prod, Fintype.card_congr E, Fintype.card_fun]
  exact ⟨fun β h0 ↦ (Complex.ofReal_ne_zero.mpr hα.ne') (by simpa [v, h0] using (hnorm β).symm),
    fun k hk β ↦ hinv ⟨k, hk⟩ β, by
    rw [hspan, finrank_span_eq_card hortho.linearIndependent, hcard]⟩

/-- Image of the fine boundary span under a factorizing ambient unitary equals the tensor product
of the coarse boundary span and the ancilla span. Source: SCP10, Observations 6.5–6.6. -/
theorem openNet_subspace_map [Group G] {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    (U : EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι × κ))
    (ψf : (B → G × G) → EuclideanSpace ℂ γ)
    (ψc : (B → G) → EuclideanSpace ℂ ι) (Ω : (B → G) → EuclideanSpace ℂ κ)
    {R : ℝ} (hR : 0 < R)
    (hstep : ∀ β, U (ψf β) = (R : ℂ) •
      physicalStateProduct (ψc (Prod.fst ∘ β)) (Ω fun b ↦ (β b).1⁻¹ * (β b).2)) :
    Submodule.map U.toLinearMap (Submodule.span ℂ (Set.range ψf)) =
      physicalSubspaceProduct (Submodule.span ℂ (Set.range ψc))
        (Submodule.span ℂ (Set.range Ω)) := by
  rw [Submodule.map_span, ← Set.range_comp, physicalSubspaceProduct_span_range]
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨β, hβ⟩ ↦ hβ ▸ ?_)
    (Submodule.span_le.mpr fun _ ⟨⟨β₁, δ⟩, h⟩ ↦ h ▸ ?_)
  · change U (ψf β) ∈ _; rw [hstep β]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(Prod.fst ∘ β, fun b ↦ (β b).1⁻¹ * (β b).2), rfl⟩)
  · change physicalStateProduct (ψc β₁) (Ω δ) ∈ _
    let β : B → G × G := fun b ↦ (β₁ b, β₁ b * δ b)
    rw [show physicalStateProduct (ψc β₁) (Ω δ) = (R : ℂ)⁻¹ • U (ψf β) by
      rw [hstep β, show Prod.fst ∘ β = β₁ from rfl,
        show (fun b ↦ (β b).1⁻¹ * (β b).2) = δ from funext fun b ↦ by simp [β],
        smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- Binary doubling bijection `Fin n × Fin 2 ≃ Fin (n * 2)`. Source: SCP10, Obs. 6.6. -/
def doubleFinEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (n * 2) :=
  ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩, fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩),
   fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)),
   fun _ ↦ Fin.ext (by dsimp; omega)⟩
/-- Restriction of a `LinearIsometryEquiv` along an equality of mapped submodules. SCP10. -/
def submoduleIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (U : E₁ ≃ₗᵢ[ℂ] E₂) (S₁ : Submodule ℂ E₁) (S₂ : Submodule ℂ E₂)
    (hmap : Submodule.map U.toLinearMap S₁ = S₂) : S₁ ≃ₗᵢ[ℂ] S₂ :=
  ({ toLinearEquiv := U.toLinearEquiv.submoduleMap S₁
     norm_map' := fun x ↦ U.norm_map x.val } : S₁ ≃ₗᵢ[ℂ] Submodule.map U.toLinearMap S₁).trans
    (LinearIsometryEquiv.ofEq _ _ hmap)
end OpenFourValentNetwork

/-! ### Open-boundary `(2w) × (2h)` rectangle (`w, h ≥ 1`) -/
section OpenRectangle

/-- Coarse vertices, interior bonds (`2wh-w-h`), and open boundary legs (`2w+2h`) of `w × h`. -/
abbrev OpenRectVertex (w h : ℕ) := Fin w × Fin h
/-- Interior coarse bonds (`2 w h - w - h`) of an open `w × h` rectangle. Source: SCP10, 6.6. -/
abbrev OpenRectInteriorBond (w h : ℕ) := (Fin (w - 1) × Fin h) ⊕ (Fin w × Fin (h - 1))
/-- Open boundary legs (`2 w + 2 h`: top, right, bottom, left) of an open `w × h` rectangle. -/
abbrev OpenRectBoundary (w h : ℕ) := Fin w ⊕ Fin h ⊕ Fin w ⊕ Fin h
/-- Tiling bijection grouping `(2w) × (2h)` open-rectangle sites into `w × h` `2 × 2` blocks. -/
def openRectTilingEquiv (w h : ℕ) : OpenRectVertex w h × Fin 4 ≃ OpenRectVertex (w * 2) (h * 2) :=
  ((Equiv.refl (OpenRectVertex w h)).prodCongr kitaevCornerEquiv).trans
    ((Equiv.prodProdProdComm (Fin w) (Fin h) (Fin 2) (Fin 2)).trans
      ((doubleFinEquiv w).prodCongr (doubleFinEquiv h)))

/-- Incidence bijection for the `w × h` open rectangle (`w, h ≥ 1`). Source: SCP10, Obs. 6.6. -/
def openRectLegEquiv (w h : ℕ) [NeZero w] [NeZero h] :
    (OpenRectInteriorBond w h × Bool) ⊕ OpenRectBoundary w h ≃ OpenRectVertex w h × Fin 4 where
  toFun
    | Sum.inl (Sum.inl (x, y), false) => ((⟨x.val, by omega⟩, y), 1)
    | Sum.inl (Sum.inl (x, y), true) => ((⟨x.val + 1, by omega⟩, y), 3)
    | Sum.inl (Sum.inr (x, y), false) => ((x, ⟨y.val, by omega⟩), 0)
    | Sum.inl (Sum.inr (x, y), true) => ((x, ⟨y.val + 1, by omega⟩), 2)
    | Sum.inr (Sum.inl x) => ((x, ⟨h - 1, Nat.sub_lt (NeZero.pos h) Nat.zero_lt_one⟩), 0)
    | Sum.inr (Sum.inr (Sum.inl y)) =>
        ((⟨w - 1, Nat.sub_lt (NeZero.pos w) Nat.zero_lt_one⟩, y), 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => ((x, ⟨0, NeZero.pos h⟩), 2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr y))) => ((⟨0, NeZero.pos w⟩, y), 3)
  invFun p := match p.2 with
    | 0 => if hy : p.1.2.val + 1 < h then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val, by omega⟩), false)
        else Sum.inr (Sum.inl p.1.1)
    | 1 => if hx : p.1.1.val + 1 < w then Sum.inl (Sum.inl (⟨p.1.1.val, by omega⟩, p.1.2), false)
        else Sum.inr (Sum.inr (Sum.inl p.1.2))
    | 2 => if hy : 0 < p.1.2.val then Sum.inl (Sum.inr (p.1.1, ⟨p.1.2.val - 1, by omega⟩), true)
        else Sum.inr (Sum.inr (Sum.inr (Sum.inl p.1.1)))
    | 3 => if hx : 0 < p.1.1.val then Sum.inl (Sum.inl (⟨p.1.1.val - 1, by omega⟩, p.1.2), true)
        else Sum.inr (Sum.inr (Sum.inr (Sum.inr p.1.2)))
  left_inv z := by
    have hw := NeZero.pos w; have hh := NeZero.pos h
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, _ | _⟩ | (x | y | x | y) <;>
      (dsimp only; split_ifs <;> first | omega | rfl)
  right_inv := fun ⟨⟨_, _⟩, j⟩ ↦ by
    fin_cases j <;> (dsimp only; split_ifs)
    all_goals dsimp only; first | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega)

/-- Pairing bijection from coarse open-rectangle boundary legs to adjacent fine boundary legs. -/
def openRectFineBoundaryEquiv (w h : ℕ) :
    OpenRectBoundary w h × Fin 2 ≃ OpenRectBoundary (w * 2) (h * 2) where
  toFun
    | (Sum.inl x, k) => Sum.inl ⟨2 * x.val + k.val, by omega⟩
    | (Sum.inr (Sum.inl y), k) => Sum.inr (Sum.inl ⟨2 * y.val + (1 - k.val), by omega⟩)
    | (Sum.inr (Sum.inr (Sum.inl x)), k) =>
        Sum.inr (Sum.inr (Sum.inl ⟨2 * x.val + k.val, by omega⟩))
    | (Sum.inr (Sum.inr (Sum.inr y)), k) =>
        Sum.inr (Sum.inr (Sum.inr ⟨2 * y.val + (1 - k.val), by omega⟩))
  invFun
    | Sum.inl x => (Sum.inl ⟨x.val / 2, by omega⟩, ⟨x.val % 2, by omega⟩)
    | Sum.inr (Sum.inl y) => (Sum.inr (Sum.inl ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inl x)) =>
        (Sum.inr (Sum.inr (Sum.inl ⟨x.val / 2, by omega⟩)), ⟨x.val % 2, by omega⟩)
    | Sum.inr (Sum.inr (Sum.inr y)) =>
        (Sum.inr (Sum.inr (Sum.inr ⟨y.val / 2, by omega⟩)), ⟨1 - y.val % 2, by omega⟩)
  left_inv := fun ⟨b, k⟩ ↦ by
    rcases b with x | y | x | y <;> fin_cases k <;> simp [Fin.ext_iff] <;> omega
  right_inv b := by rcases b with x | y | x | y <;> simp [Fin.ext_iff] <;> omega

private def openRectFineBondEquiv (w h : ℕ) :
    (OpenRectInteriorBond w h × Fin 2) ⊕ (OpenRectVertex w h × Fin 4) ≃
      OpenRectInteriorBond (w * 2) (h * 2) where
  toFun
    | Sum.inl (Sum.inl (x, y), k) =>
        Sum.inl (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val + (1 - k.val), by omega⟩)
    | Sum.inl (Sum.inr (x, y), k) =>
        Sum.inr (⟨2 * x.val + k.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 0) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩)
    | Sum.inr ((x, y), 1) => Sum.inr (⟨2 * x.val + 1, by omega⟩, ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 2) => Sum.inl (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
    | Sum.inr ((x, y), 3) => Sum.inr (⟨2 * x.val, by omega⟩, ⟨2 * y.val, by omega⟩)
  invFun
    | Sum.inl (x, y) => if hx : x.val % 2 = 1 then
        Sum.inl (Sum.inl (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), ⟨1 - y.val % 2, by omega⟩)
      else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), if y.val % 2 = 1 then 0 else 2)
    | Sum.inr (x, y) => if hy : y.val % 2 = 1 then
        Sum.inl (Sum.inr (⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), ⟨x.val % 2, by omega⟩)
      else Sum.inr ((⟨x.val / 2, by omega⟩, ⟨y.val / 2, by omega⟩), if x.val % 2 = 1 then 1 else 3)
  left_inv z := by
    rcases z with ⟨⟨x, y⟩ | ⟨x, y⟩, k⟩ | ⟨⟨x, y⟩, i⟩
    · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
    · fin_cases k <;> (dsimp only; split_ifs <;> first | omega | (simp [Fin.ext_iff]; omega))
    · fin_cases i <;> (dsimp only; split_ifs <;>
        first | omega | (simp [Fin.ext_iff]; done) | (simp [Fin.ext_iff]; omega))
  right_inv e := by
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ <;> (dsimp only; split_ifs <;> simp [Fin.ext_iff] <;> omega)

variable {G P : Type*}

/-- Open-boundary regular PEPS state on a `w × h` rectangle (`w, h ≥ 1`). SCP10, 6.6 & 6.9. -/
def openRectRegularState [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (β : OpenRectBoundary w h → G) :
    EuclideanSpace ℂ (OpenRectVertex w h → P) :=
  openNetState (openRectLegEquiv w h) (fun _ ↦ (1 : G)) a β
/-- Fine open-boundary regular PEPS state on the `(2w) × (2h)` rectangle (`w, h ≥ 1`). SCP10. -/
def openRectFineState [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (β : OpenRectBoundary w h → G × G) :
    EuclideanSpace ℂ (OpenRectVertex (w * 2) (h * 2) → P) :=
  openRectRegularState (w * 2) (h * 2) a fun b ↦
    let p := (openRectFineBoundaryEquiv w h).symm b; if p.2 = 0 then (β p.1).1 else (β p.1).2
/-- Depth-1 blockwise ambient unitary matrix `⨂_v Uloc` on `(2w) × (2h)` open-rectangle spins. -/
def openRectTwoByTwoAmbientMatrix {w h : ℕ} (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) :
    Matrix (OpenRectVertex (w * 2) (h * 2) → P) (OpenRectVertex (w * 2) (h * 2) → P) ℂ :=
  openNetAmbientMatrix (P := P) (openRectTilingEquiv w h) Uloc
/-- The depth-1 blockwise open-rectangle matrix is unitary. Source: SCP10, Obs. 6.6. -/
theorem openRectTwoByTwoAmbientMatrix_mem_unitaryGroup [Fintype P] [DecidableEq P] {w h : ℕ}
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    openRectTwoByTwoAmbientMatrix (w := w) (h := h) (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) ∈
      Matrix.unitaryGroup (OpenRectVertex (w * 2) (h * 2) → P) ℂ :=
  openNetAmbientMatrix_mem_unitaryGroup (P := P) (openRectTilingEquiv w h) Uloc
/-- Depth-1 ambient unitary renormalization on the `(2w) × (2h)` open rectangle. SCP10, 6.6. -/
def openRectTwoByTwoRenormUnitary [Fintype P] [DecidableEq P] {w h : ℕ}
    (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ) :
    EuclideanSpace ℂ (OpenRectVertex (w * 2) (h * 2) → P) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((OpenRectVertex w h → P) × (OpenRectVertex w h → Fin 3 → P)) :=
  openNetRenormUnitary (openRectTilingEquiv w h) Uloc
/-- Embedded ancilla state on the `w × h` open rectangle (`2wh - w - h` interior Bell pairs and
`2w + 2h` fixed boundary surplus states `δ`, embedded via `ι`). SCP10, Obs. 6.5–6.6. -/
def openRectEmbeddedAncillaState [Group G] [Fintype G] [DecidableEq P] (w h : ℕ)
    [NeZero w] [NeZero h] (ι : (Fin 4 → G) ↪ (Fin 3 → P)) (δ : OpenRectBoundary w h → G) :
    EuclideanSpace ℂ (OpenRectVertex w h → Fin 3 → P) :=
  openNetEmbeddedAncilla (openRectLegEquiv w h) ι δ
/-- Exact orthonormality inner product of `openRectEmbeddedAncillaState`. Source: SCP10, 6.5–6.6. -/
theorem inner_openRectEmbeddedAncillaState [Group G] [Fintype G] [DecidableEq G] [Fintype P]
    [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h] (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (δ₁ δ₂ : OpenRectBoundary w h → G) :
    ⟪openRectEmbeddedAncillaState w h ι δ₁, openRectEmbeddedAncillaState w h ι δ₂⟫_ℂ =
      if δ₁ = δ₂ then 1 else 0 :=
  openNetEmbeddedAncilla_inner (openRectLegEquiv w h) ι δ₁ δ₂
/-- The `|G|^{2(w+h)}` embedded open-rectangle ancilla states form an orthonormal family. SCP10. -/
theorem orthonormal_openRectEmbeddedAncillaState [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (ι : (Fin 4 → G) ↪ (Fin 3 → P)) :
    Orthonormal ℂ (openRectEmbeddedAncillaState w h (G := G) ι) := by
  classical
  exact orthonormal_iff_ite.mpr (inner_openRectEmbeddedAncillaState w h ι)
/-- Positive renormalization scale `(√(|G| c^3))^{wh} (√|G|)^{2wh - w - h}` on the rectangle. -/
def openRectTwoByTwoScale (G : Type*) [Fintype G] (w h : ℕ) (c : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) ^ (w * h) *
    Real.sqrt (Fintype.card G : ℝ) ^ (2 * w * h - w - h)
/-- The open-rectangle renormalization scale is strictly positive for `c > 0`. SCP10, Obs. 6.6. -/
theorem openRectTwoByTwoScale_pos [Group G] [Fintype G] (w h : ℕ) (c : ℝ) (hc : 0 < c) :
    0 < openRectTwoByTwoScale G w h c :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (pow_pos hc 3))) _) (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _)

private theorem forall_fin_four {Q : Fin 4 → Prop}
    (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ i : Fin 4, Q i := fun i ↦ by
  fin_cases i <;> assumption

private theorem openRectFineState_eq_blocked [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) (β : OpenRectBoundary w h → G × G)
    (τ : OpenRectVertex w h → Fin 4 → P) :
    openRectFineState w h a β ((openNetPhysEquiv (P := P) (openRectTilingEquiv w h)).symm τ) =
      openNetBlockedState (openRectLegEquiv w h) (fun _ ↦ (1 : G)) a β τ := by
  refine openNetFine_eq_blocked_of_legs (openRectLegEquiv w h)
    (openRectLegEquiv (w * 2) (h * 2)) (openRectTilingEquiv w h) (openRectFineBondEquiv w h)
    (fun _ ↦ (1 : G)) (fun _ ↦ (1 : G)) a β _ τ fun η xint ⟨x, y⟩ ↦ ?_
  have hw := NeZero.pos w; have hh := NeZero.pos h
  have hc0 : kitaevCornerEquiv 0 = (1, 1) := rfl; have hc1 : kitaevCornerEquiv 1 = (1, 0) := rfl
  have hc2 : kitaevCornerEquiv 2 = (0, 0) := rfl; have hc3 : kitaevCornerEquiv 3 = (0, 1) := rfl
  refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_
  all_goals
    simp only [twoByTwoSiteLegs, openRectTilingEquiv, doubleFinEquiv, openLegConfig,
      openRectLegEquiv, hc0, hc1, hc2, hc3, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.prodProdProdComm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      Prod.map_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, add_zero]
    split_ifs <;> try omega
    all_goals
      simp only [openNetBondPackEquiv, openRectFineBondEquiv, openRectFineBoundaryEquiv,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, one_smul]
      try split_ifs <;> try omega
      all_goals
        try simp only [Fin.ext_iff, Fin.val_zero]
        try split_ifs <;> try omega
        all_goals first
          | (apply congrArg (fun p : OpenRectVertex w h ↦ xint p _);
              exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).1)
              | apply congrArg (fun e : OpenRectInteriorBond w h ↦ (η e).2)
             congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          | (first
              | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).1)
              | apply congrArg (fun b : OpenRectBoundary w h ↦ (β b).2)
             first
               | exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
               | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
               | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
               | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega)))

/-- **Deterministic depth-1 ambient unitary renormalization on the `(2w) × (2h)` open rectangle
(`w, h ≥ 1`):** `Uloc` and `ι` map every fine open-boundary state `Ψ_f^{open}(β)` (forward,
inverse, unnormalized, and normalized) onto `Ψ_c^{open}(Prod.fst ∘ β) ⊗ Ω^{open}(δ)` with
globally `G`-invariant `δ e = (β e).1⁻¹ * (β e).2`. Source: SCP10, Observations 6.5–6.6. -/
theorem openRectTwoByTwoRenormUnitary_state [Group G] [Fintype G] [Fintype P] [DecidableEq P]
    (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ) (ι : (Fin 4 → G) ↪ (Fin 3 → P))
    (c : ℝ) (hc : 0 < c) (Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ)
    (hU : (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ) * twoByTwoBlockMatrix a =
      (Real.sqrt ((Fintype.card G : ℝ) * c ^ 3) : ℂ) • twoByTwoEmbeddedSurplusMatrix a ι)
    (β : OpenRectBoundary w h → G × G) :
    let ψf := openRectFineState w h a β
    let ψc := openRectRegularState w h a (Prod.fst ∘ β)
    let δ : OpenRectBoundary w h → G := fun e ↦ (β e).1⁻¹ * (β e).2
    let Ω := openRectEmbeddedAncillaState w h ι δ
    let R := openRectTwoByTwoScale G w h c
    openRectTwoByTwoRenormUnitary Uloc ψf = (R : ℂ) • physicalStateProduct ψc Ω ∧
      (openRectTwoByTwoRenormUnitary Uloc).symm (physicalStateProduct ψc Ω) = (R : ℂ)⁻¹ • ψf ∧
      openRectTwoByTwoRenormUnitary Uloc ((‖ψf‖ : ℂ)⁻¹ • ψf) =
        physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω ∧
      (openRectTwoByTwoRenormUnitary Uloc).symm
          (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) Ω) = (‖ψf‖ : ℂ)⁻¹ • ψf ∧
      ∀ (g : G) (e : OpenRectBoundary w h), (g * (β e).1)⁻¹ * (g * (β e).2) = δ e := by
  dsimp only
  have hE : Fintype.card (OpenRectInteriorBond w h) = 2 * w * h - w - h := by
    have hw := NeZero.pos w; have hh := NeZero.pos h; have hle : w + h ≤ 2 * w * h := by nlinarith
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    zify [hw, hh, show w ≤ 2 * w * h by omega, show h ≤ 2 * w * h - w by omega]; ring
  have hfwd : openRectTwoByTwoRenormUnitary Uloc (openRectFineState w h a β) =
      (openRectTwoByTwoScale G w h c : ℂ) • physicalStateProduct
        (openRectRegularState w h a (Prod.fst ∘ β))
        (openRectEmbeddedAncillaState w h ι (fun e ↦ (β e).1⁻¹ * (β e).2)) := by
    rw [show openRectTwoByTwoScale G w h c = openNetScale G (OpenRectVertex w h)
      (OpenRectInteriorBond w h) c by simp [openNetScale, openRectTwoByTwoScale, hE]]
    exact openNetRenormUnitary_blocked (openRectLegEquiv w h) (openRectTilingEquiv w h)
      (fun _ ↦ (1 : G)) a ι c Uloc hU β _ (openRectFineState_eq_blocked w h a β)
  have hRpos := openRectTwoByTwoScale_pos (G := G) w h c hc
  have hnorm := LinearIsometry.normalized_physicalStateProduct
    (openRectTwoByTwoRenormUnitary (w := w) (h := h) Uloc).toLinearIsometry _ _ _ hRpos
    ((orthonormal_openRectEmbeddedAncillaState w h ι).1 _) hfwd
  refine ⟨hfwd, (openRectTwoByTwoRenormUnitary Uloc).injective ?_, hnorm,
    (openRectTwoByTwoRenormUnitary Uloc).injective ?_, fun g e ↦ by simp [mul_inv_rev, mul_assoc]⟩
  · rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hfwd, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hRpos.ne'), one_smul]
  · rw [LinearIsometryEquiv.apply_symm_apply]; exact hnorm.symm

/-- The boundary-to-bulk physical image of the `w × h` open-rectangle regular PEPS. SCP10. -/
def openRectBoundaryImage [Group G] [Fintype G] (w h : ℕ) [NeZero w] [NeZero h]
    (a : (Fin 4 → G) → P → ℂ) : Submodule ℂ (EuclideanSpace ℂ (OpenRectVertex w h → P)) :=
  Submodule.span ℂ (Set.range (openRectRegularState w h a))

private theorem openRect_gram_and_dim [Group G] [Fintype G] [Fintype P] (w h : ℕ)
    [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    (∀ β, openRectRegularState w h a β ≠ 0) ∧
    (∀ (g : G) (β : OpenRectBoundary w h → G),
      openRectRegularState w h a (g • β) = openRectRegularState w h a β) ∧
    Module.finrank ℂ (openRectBoundaryImage w h a) = Fintype.card G ^ (2 * (w + h) - 1) := by
  classical
  have hw := NeZero.pos w; have hh := NeZero.pos h
  have : Nonempty (OpenRectBoundary w h) := ⟨Sum.inl ⟨0, hw⟩⟩
  obtain ⟨hne, hinv, hdim⟩ := openNet_subgroup_gram_dim (openRectLegEquiv w h) (fun _ ↦ (1 : G))
    a ha (⊤ : Subgroup G) (⟨0, hw⟩, ⟨0, hh⟩) fun q ↦ ⟨fun hq ↦ ⟨by
      have hy0 (y : ℕ) (hy : y < h) : q (⟨0, hw⟩, ⟨y, hy⟩) = q (⟨0, hw⟩, ⟨0, hh⟩) := by
        induction y with
        | zero => rfl
        | succ n ih =>
          have hs : q (⟨0, hw⟩, ⟨n, by omega⟩) = q (⟨0, hw⟩, ⟨n + 1, hy⟩) := by
            simpa [openRectLegEquiv] using hq (Sum.inr (⟨0, hw⟩, ⟨n, by omega⟩))
          exact hs.symm.trans (ih (by omega))
      have hxy (x : ℕ) (hx : x < w) (y : Fin h) : q (⟨x, hx⟩, y) = q (⟨0, hw⟩, y) := by
        induction x with
        | zero => rfl
        | succ n ih =>
          have hs : q (⟨n, by omega⟩, y) = q (⟨n + 1, hx⟩, y) := by
            simpa [openRectLegEquiv] using hq (Sum.inl (⟨n, by omega⟩, y))
          exact hs.symm.trans (ih (by omega))
      funext ⟨x, y⟩; exact (hxy x.val x.isLt y).trans (hy0 y.val y.isLt), trivial⟩,
      fun ⟨hq, _⟩ _ ↦ by rw [hq]; simp⟩
  have hB : Fintype.card (OpenRectBoundary w h) = 2 * (w + h) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have htop : Fintype.card (⊤ : Subgroup G) = Fintype.card G :=
    Fintype.card_congr (Equiv.ofBijective (fun k : (⊤ : Subgroup G) ↦ (k : G))
      ⟨fun _ _ h ↦ Subtype.ext h, fun g ↦ ⟨⟨g, trivial⟩, rfl⟩⟩)
  rw [hB, htop, show Fintype.card G ^ (2 * (w + h)) = Fintype.card G ^ (2 * (w + h) - 1) *
      Fintype.card G by rw [← pow_succ]; congr 1; omega] at hdim
  exact ⟨hne, fun g β ↦ hinv g trivial β, Nat.eq_of_mul_eq_mul_right Fintype.card_pos hdim⟩

/-- The `w × h` open-rectangle boundary-to-bulk physical image has exact dimension
`|G|^{2(w+h) - 1}` for all `w, h ≥ 1`. Source: SCP10, Obs. 6.6 & Thm. 6.9. -/
theorem finrank_openRectBoundaryImage [Group G] [Fintype G] [Fintype P] (w h : ℕ)
    [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    Module.finrank ℂ (openRectBoundaryImage w h a) = Fintype.card G ^ (2 * (w + h) - 1) :=
  (openRect_gram_and_dim w h a ha).2.2

/-- **Open-rectangle `(2w) × (2h)` ambient unitary renormalization capstone (`w, h ≥ 1`):**
the exact same local block unitary `Uloc` and surplus embedding `ι` from
`exists_localTwoByTwoAmbientUnitary` induce a full depth-1 ambient unitary mapping every fine
open-boundary state and coherent boundary superposition onto `Im(Ψ_c^{open}) ⊗ span{Ω(δ)}`,
realizing `|G|^{4(w+h) - 1} = |G|^{2(w+h) - 1} · |G|^{2(w+h)}`. Source: SCP10, Obs. 6.5–6.6. -/
theorem exists_regularTwoByTwoOpenRectAmbientUnitary_subspace [Group G] [Fintype G] [Fintype P]
    [DecidableEq P] (w h : ℕ) [NeZero w] [NeZero h] (a : (Fin 4 → G) → P → ℂ)
    (ha : IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap a)) :
    let Imf := openRectBoundaryImage (w * 2) (h * 2) a
    let Imc := openRectBoundaryImage w h a
    ∃ c : ℝ, 0 < c ∧ ∃ ι : (Fin 4 → G) ↪ (Fin 3 → P),
      ∃ Uloc : Matrix.unitaryGroup (Fin 4 → P) ℂ,
        let Uamb := openRectTwoByTwoAmbientMatrix (w := w) (h := h)
          (Uloc : Matrix (Fin 4 → P) (Fin 4 → P) ℂ)
        let Uren := openRectTwoByTwoRenormUnitary (w := w) (h := h) Uloc
        let Ω := openRectEmbeddedAncillaState w h (G := G) ι
        let Lanc := Submodule.span ℂ (Set.range Ω)
        let R := openRectTwoByTwoScale G w h c
        (Uambᴴ * Uamb = 1 ∧ Uamb * Uambᴴ = 1) ∧ Orthonormal ℂ Ω ∧
          (∀ β : OpenRectBoundary w h → G × G,
            let ψf := openRectFineState w h a β
            let ψc := openRectRegularState w h a (Prod.fst ∘ β)
            let δ : OpenRectBoundary w h → G := fun e ↦ (β e).1⁻¹ * (β e).2
            ψf ≠ 0 ∧ ψc ≠ 0 ∧
              Uren ψf = (R : ℂ) • physicalStateProduct ψc (Ω δ) ∧
              Uren.symm (physicalStateProduct ψc (Ω δ)) = (R : ℂ)⁻¹ • ψf ∧
              Uren ((‖ψf‖ : ℂ)⁻¹ • ψf) = physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ) ∧
              Uren.symm (physicalStateProduct ((‖ψc‖ : ℂ)⁻¹ • ψc) (Ω δ)) = (‖ψf‖ : ℂ)⁻¹ • ψf ∧
              ∀ g : G, openRectFineState w h a (g • β) = ψf ∧
                openRectRegularState w h a (g • (Prod.fst ∘ β)) = ψc ∧
                ∀ e, (g * (β e).1)⁻¹ * (g * (β e).2) = δ e) ∧
          (∀ z : (OpenRectBoundary w h → G × G) → ℂ,
            Uren (∑ β, z β • openRectFineState w h a β) =
              (R : ℂ) • ∑ β, z β • physicalStateProduct
                (openRectRegularState w h a (Prod.fst ∘ β))
                (Ω fun e ↦ (β e).1⁻¹ * (β e).2)) ∧
          Submodule.map Uren.toLinearMap Imf = physicalSubspaceProduct Imc Lanc ∧
          (∃ Φ : Imf ≃ₗᵢ[ℂ] physicalSubspaceProduct Imc Lanc,
            ∀ x : Imf, (Φ x).val = Uren x.val) ∧
          Module.finrank ℂ Imf = Fintype.card G ^ (4 * (w + h) - 1) ∧
          Module.finrank ℂ Imc = Fintype.card G ^ (2 * (w + h) - 1) ∧
          Module.finrank ℂ Lanc = Fintype.card G ^ (2 * (w + h)) ∧
          Module.finrank ℂ Imf = Module.finrank ℂ Imc * Module.finrank ℂ Lanc := by
  dsimp only; let ι := regularFourLegSurplusAncillaEmb ha
  obtain ⟨c, hc, Uloc, hU, _⟩ := exists_localTwoByTwoAmbientUnitary a ha ι
  have hUamb := openRectTwoByTwoAmbientMatrix_mem_unitaryGroup (w := w) (h := h) Uloc
  have hortho := orthonormal_openRectEmbeddedAncillaState w h (G := G) ι
  obtain ⟨hne_c, hinv_c, hdim_c⟩ := openRect_gram_and_dim w h a ha
  obtain ⟨hne_f, hinv_f, hdim_f⟩ := openRect_gram_and_dim (w * 2) (h * 2) a ha
  have hstep (β) := openRectTwoByTwoRenormUnitary_state w h a ι c hc Uloc hU β
  have hrange : Set.range (openRectFineState w h a) =
      Set.range (openRectRegularState (w * 2) (h * 2) a) := by
    ext ψ; refine ⟨fun ⟨β, hβ⟩ ↦ ⟨_, hβ⟩, fun ⟨βf, hβf⟩ ↦ ⟨fun e ↦
      (βf (openRectFineBoundaryEquiv w h (e, 0)), βf (openRectFineBoundaryEquiv w h (e, 1))), ?_⟩⟩
    rw [← hβf]; unfold openRectFineState; congr 1; funext b
    obtain ⟨⟨e, k⟩, rfl⟩ := (openRectFineBoundaryEquiv w h).surjective b; fin_cases k <;> simp
  have hmap : Submodule.map (openRectTwoByTwoRenormUnitary (w := w) (h := h) Uloc).toLinearMap
        (openRectBoundaryImage (w * 2) (h * 2) a) =
      physicalSubspaceProduct (openRectBoundaryImage w h a)
        (Submodule.span ℂ (Set.range (openRectEmbeddedAncillaState w h (G := G) ι))) := by
    rw [openRectBoundaryImage, ← hrange]
    exact openNet_subspace_map (openRectTwoByTwoRenormUnitary Uloc) _ _ _
      (openRectTwoByTwoScale_pos (G := G) w h c hc) fun β ↦ (hstep β).1
  refine ⟨c, hc, ι, Uloc,
    ⟨by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUamb,
     by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUamb⟩,
    hortho, fun β ↦ ?_, fun z ↦ ?_, hmap,
    ⟨submoduleIsometryEquiv (openRectTwoByTwoRenormUnitary Uloc) _ _ hmap, fun _ ↦ rfl⟩,
    by simpa [show 2 * (w * 2 + h * 2) = 4 * (w + h) by omega] using hdim_f, hdim_c, by
      rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fun]; congr 1
      simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
  · obtain ⟨hfwd, hinv, hnorm, hnorm_inv, hδ⟩ := hstep β
    refine ⟨hne_f _, hne_c _, hfwd, hinv, hnorm, hnorm_inv, fun g ↦ ⟨?_, hinv_c g _, hδ g⟩⟩
    change openRectRegularState (w * 2) (h * 2) a _ = _
    rw [show (fun b ↦ let p := (openRectFineBoundaryEquiv w h).symm b
        if p.2 = 0 then ((g • β) p.1).1 else ((g • β) p.1).2) =
      g • (fun b ↦ let p := (openRectFineBoundaryEquiv w h).symm b
        if p.2 = 0 then (β p.1).1 else (β p.1).2) from funext fun b ↦ by dsimp; split_ifs <;> rfl]
    exact hinv_f g _
  · rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, (hstep β).1, smul_comm]
  · rw [(submoduleIsometryEquiv (openRectTwoByTwoRenormUnitary (w := w) (h := h) Uloc)
      _ _ hmap).toLinearEquiv.finrank_eq, finrank_physicalSubspaceProduct]

end OpenRectangle
end TNLean.PEPS
