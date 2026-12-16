/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfAxioms
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointNonunitalEnlargedWeakHopf
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.NonunitalEnlargedWeakHopf

/-!
# Active single-block weak-Hopf realization via `JointMixedFusionData` at `s = 1`

Specializes the unified multi-block weak-Hopf realization (`JointMixedFusionData` at `s = 1`,
`w ≡ 1`) to the active square space `Fin ((D₀ + D₁) * (D₀ + D₁))` via `singleBlockJointPhysEquiv`:

* `WeakHopfRepresentation.reindexPhysical`: transports any unital `WeakHopfRepresentation` along
  a physical bijection `e : Fin d ≃ Fin d'`, preserving `H`, `virt`, `pullThrough`, and `integral`.
* `MixedActiveMultiplicityFusionData` (with `ofLeftEndpointDistinct`, `ofFusionLMatrix`,
  `ofScalarGramMultOne`, `ofOneSiteSpan`, and `toJoint`): embeds single-block active fusion data
  for arbitrary `r ≥ 1` and dependent multiplicities `m : Fin r → ℕ` (`m unit = 1`) into
  `JointMixedFusionData`, delegating the unblocked weak-Hopf representation, completed enlarged
  parent path, enlarged nonunital weak-Hopf lift, and all Böhm--Nill--Szlachányi C\*-weak-Hopf
  axioms onto the unified multi-block theorems.

**Scope restriction (scalar Gram / dual-gauge alignment, complete endpoint fusion, and antipode
sector-isometry):** deriving cross-sector slice adjoints without changing virtual coordinates uses
the scalar physical Gram condition (`ActiveMixedWeakHopfObstruction`); weak-counit multiplicativity
uses complete endpoint fusion; and the antipode axioms use blocked-word sector row/column isometry
at `spanLength`. Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, §5 (`REsubmission.tex`, 1584--1692), App. B.
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Cirac--Pérez-García--Schuch--Verstraete, `arXiv:1606.00608`, lines 317--345.
* Molnár et al., `arXiv:2204.05940v1`, Section 4, Proposition 5.4, and Section 6.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators ComplexOrder TensorProduct
open ManyBody MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual WeakHopfRepresentation
  NonunitalWeakHopfRepresentation physicalAdjointTensor)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)
open MPOTensor.PreBialgebraDual (comul₂ mul₃)

noncomputable section

namespace MPOTensor.WeakHopfRepresentation

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
  [StarRing H] [StarModule ℂ H] {d d' D : ℕ}

/-- Transport a unital `WeakHopfRepresentation` along a physical coordinate bijection `e`,
preserving the dual algebra `H`, `virt`, `pullThrough`, and `integral` definitionally. -/
def reindexPhysical (W : WeakHopfRepresentation H d D) (e : Fin d ≃ Fin d') :
    WeakHopfRepresentation H d' D where
  phys := (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp W.phys
  phys_mul x y := by
    change Matrix.reindex e e (W.phys (x * y)) =
      Matrix.reindex e e (W.phys x) * Matrix.reindex e e (W.phys y)
    rw [W.phys_mul]; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm _).symm
  phys_one := by
    change Matrix.reindex e e (W.phys 1) = 1
    rw [W.phys_one]; ext i j; simp [Matrix.one_apply]
  phys_star x := by
    change Matrix.reindex e e (W.phys (star x)) = (Matrix.reindex e e (W.phys x))ᴴ
    rw [W.phys_star, Matrix.conjTranspose_reindex]
  virt := W.virt; virt_injective := W.virt_injective
  comul_mul := W.comul_mul; comul_star := W.comul_star
  pullThrough := W.pullThrough; integral := W.integral
  mul'_map_comul_integral := W.mul'_map_comul_integral

/-- The operator tensor of `W.reindexPhysical e` is `W.tensor` reindexed by `e.symm`. -/
@[simp] theorem reindexPhysical_tensor (W : WeakHopfRepresentation H d D) (e : Fin d ≃ Fin d')
    (i j : Fin d') : (W.reindexPhysical e).tensor (i, j) = W.tensor (e.symm i, e.symm j) := rfl

end MPOTensor.WeakHopfRepresentation

namespace MPSTensor.MPOSymmetry

section SingleBlockBridge

private def singleBlockJointPhysRawEquiv (D₀ D₁ : ℕ) :
    JointMixedPhysical (D₀ * D₀) (D₁ * D₁) (fun _ : Fin 1 ↦ D₀) (fun _ : Fin 1 ↦ D₁) ≃
      (Fin D₀ ⊕ Fin D₁) × (Fin D₀ ⊕ Fin D₁) where
  toFun
    | .inl i => let rs := finProdFinEquiv.symm i; (.inl rs.fst, .inl rs.snd)
    | .inr (.inl ⟨_, r, s⟩) => (.inl r, .inr s)
    | .inr (.inr (.inl ⟨_, r, s⟩)) => (.inr r, .inl s)
    | .inr (.inr (.inr i)) => let rs := finProdFinEquiv.symm i; (.inr rs.fst, .inr rs.snd)
  invFun
    | (.inl r, .inl s) => .inl (finProdFinEquiv (r, s))
    | (.inl r, .inr s) => .inr (.inl ⟨0, r, s⟩)
    | (.inr r, .inl s) => .inr (.inr (.inl ⟨0, r, s⟩))
    | (.inr r, .inr s) => .inr (.inr (.inr (finProdFinEquiv (r, s))))
  left_inv x := by
    rcases x with i | ⟨z, r, s⟩ | ⟨z, r, s⟩ | i
    · exact congrArg Sum.inl (finProdFinEquiv.apply_symm_apply i)
    · rw [Fin.eq_zero z]
    · rw [Fin.eq_zero z]
    · exact congrArg (fun t ↦ Sum.inr (Sum.inr (Sum.inr t))) (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by rcases x with ⟨r | r, s | s⟩ <;> simp

/-- Canonical physical bijection identifying the `s = 1` polar-compressed `JointMixedPhysical`
alphabet with the single-block active square alphabet `Fin ((D₀ + D₁) * (D₀ + D₁))`. -/
def singleBlockJointPhysEquiv (D₀ D₁ : ℕ) :
    Fin (jointMixedPhysicalDim (D₀ * D₀) (D₁ * D₁)
        (fun _ : Fin 1 ↦ D₀) (fun _ : Fin 1 ↦ D₁)) ≃
      Fin ((D₀ + D₁) * (D₀ + D₁)) :=
  ((Fintype.equivFin _).symm.trans (singleBlockJointPhysRawEquiv D₀ D₁)).trans
    (mixedEndpointPhysicalEquiv D₀ D₁)

/-- Under `singleBlockJointPhysEquiv`, `mixedEndpointMPO` agrees entrywise with `s = 1`
`jointMixedMPO`. Source: GLM23, Section 5. -/
theorem mixedEndpointMPO_eq_jointMixedMPO_reindex {D₀ D₁ χ₀ χ₁ m : ℕ}
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ) (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁ (i, j) =
      jointMixedMPO (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun _ _ ↦ m) T₀ T₁ (fun _ _ ↦ V₀) (fun _ _ ↦ V₁) (fun _ _ ↦ W₀) (fun _ _ ↦ W₁)
        ((singleBlockJointPhysEquiv D₀ D₁).symm i, (singleBlockJointPhysEquiv D₀ D₁).symm j) := by
  obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
  ext x y
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  simp only [mixedEndpointMPO_physicalEquiv, singleBlockJointPhysEquiv, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, Equiv.symm_symm, jointMixedMPO_equivFin, Matrix.submatrix_apply]
  rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;> rcases l with l | l <;>
    rcases x with x | x <;> rcases y with y | y <;>
    simp [singleBlockJointPhysRawEquiv, mixedEndpointMPOLetter, jointMixedMPOLetter]

private theorem blocksNotGaugePhaseEquiv_of_reindex {α β : Type} {r : ℕ} {dim : Fin r → ℕ}
    {A : ∀ k : Fin r, MPTensor α (Fin (dim k))} {B : ∀ k : Fin r, MPTensor β (Fin (dim k))}
    (e : α ≃ β) (hAB : ∀ k p, A k p = B k (e p)) (hB : BlocksNotGaugePhaseEquiv B) :
    BlocksNotGaugePhaseEquiv A := by
  intro a b hab hdim ⟨X, ζ, hζ, hX⟩
  have hcast : ∀ {γ : Type} {n k : ℕ} (h : n = k) (T : MPTensor γ (Fin n)) (p : γ),
      cast (congr_arg (fun t ↦ MPTensor γ (Fin t)) h) T p =
        (T p).submatrix (finCongr h).symm (finCongr h).symm := fun h T p ↦ by subst h; rfl
  refine hB a b hab hdim ⟨X, ζ, hζ, fun q ↦ ?_⟩
  have h' := hX (e.symm q)
  rw [hcast hdim, hAB, hAB, Equiv.apply_symm_apply] at h'
  rw [hcast hdim]
  exact h'

private theorem blocksNotGaugePhaseEquiv_mixedEndpointMPO_iff_joint {r D₀ D₁ : ℕ}
    {χ₀ χ₁ m : Fin r → ℕ}
    (T₀ : ∀ a : Fin r, MPOTensor (D₀ * D₀) (χ₀ a))
    (T₁ : ∀ a : Fin r, MPOTensor (D₁ * D₁) (χ₁ a))
    (VA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (VA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₀ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (WA₁ : ∀ a : Fin r, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ) :
    BlocksNotGaugePhaseEquiv
        (fun a ↦ mixedEndpointMPO (T₀ a) (T₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) ↔
      BlocksNotGaugePhaseEquiv
        (fun a ↦ jointMixedMPO (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
          (M := fun _ _ ↦ m a) (T₀ a) (T₁ a) (fun _ _ ↦ VA₀ a) (fun _ _ ↦ VA₁ a)
          (fun _ _ ↦ WA₀ a) (fun _ _ ↦ WA₁ a)) := by
  let e := singleBlockJointPhysEquiv D₀ D₁
  refine ⟨blocksNotGaugePhaseEquiv_of_reindex (e.prodCongr e) (fun a ⟨p, q⟩ ↦ ?_),
    blocksNotGaugePhaseEquiv_of_reindex (e.symm.prodCongr e.symm)
      (fun a ⟨i, j⟩ ↦ mixedEndpointMPO_eq_jointMixedMPO_reindex _ _ _ _ _ _ i j)⟩
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply]
  rw [mixedEndpointMPO_eq_jointMixedMPO_reindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem wordTupleSpanTop_one_singleton {d D : ℕ} {A : MPSTensor d D}
    (hA : Kraus.IsInjective A) : WordTupleSpanTop (fun _ : Fin 1 ↦ A) 1 := by
  refine top_unique fun M _ ↦ ?_
  have hM0 : M 0 ∈ Submodule.span ℂ (Set.range A) := hA ▸ Submodule.mem_top
  rw [show M = fun _ : Fin 1 ↦ M 0 from funext fun a ↦ by rw [Fin.eq_zero a]]
  generalize M 0 = N at hM0
  induction hM0 using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨i, rfl⟩ := hX
    exact Submodule.subset_span ⟨fun _ ↦ i, funext fun a ↦ by
      simp [MPSTensor.wordTuple, List.ofFn_succ]⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => exact Submodule.smul_mem _ c hx

private theorem isBiorthogonalDecomposition_sigmaFinOne {d D χ m : ℕ}
    {T : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : Fin m ↦ A) V W) :
    IsBiorthogonalDecomposition (MPOTensor.actTensor T A) (fun _ : (_ : Fin 1) × Fin m ↦ A)
      (fun q ↦ V q.snd) (fun q ↦ W q.snd) where
  retract q := h.retract q.snd
  orthogonal q₁ q₂ hq := h.orthogonal q₁.snd q₂.snd fun h2 ↦
    hq (Sigma.ext (Subsingleton.elim _ _) (by simpa using h2))
  letter i := by rw [h.letter i, Fintype.sum_sigma, Fin.sum_univ_one]

private theorem isNormal_endpoints_of_mixedEndpointMPO_isInjective {D₀ D₁ χ₀ χ₁ m : ℕ}
    {T₀ : MPOTensor (D₀ * D₀) χ₀} {T₁ : MPOTensor (D₁ * D₁) χ₁}
    {V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ}
    {V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ}
    {W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ}
    {W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ}
    (hInj : Kraus.IsInjective (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)) :
    Kraus.IsNormal T₀ ∧ Kraus.IsNormal T₁ := by
  have hProj {χ' d' : ℕ} {T' : MPOTensor d' χ'}
      (π : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ →ₗ[ℂ] Matrix (Fin χ') (Fin χ') ℂ)
      (hsurj : Function.Surjective π)
      (hmem : ∀ r s k l, π ((mixedEndpointMPOLetter T₀ T₁ V₀ V₁ W₀ W₁ r s k l).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) ∈ Submodule.span ℂ (Set.range T')) :
      Kraus.IsNormal T' := by
    have hI : Kraus.IsInjective T' := top_unique <| by
      have htop : Submodule.map π
          (Submodule.span ℂ (Set.range (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁))) = ⊤ := by
        rw [hInj, Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
      rw [← htop, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
      obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
      rw [mixedEndpointMPO_physicalEquiv]
      exact hmem r s k l
    exact ⟨1, Nat.one_pos, Kraus.isNBlkInjective_one_of_isInjective hI⟩
  let π₀ : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ →ₗ[ℂ] Matrix (Fin χ₀) (Fin χ₀) ℂ :=
    { toFun := fun X α β ↦ X (finSumFinEquiv (.inl α)) (finSumFinEquiv (.inl β))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₁ : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ →ₗ[ℂ] Matrix (Fin χ₁) (Fin χ₁) ℂ :=
    { toFun := fun X α β ↦ X (finSumFinEquiv (.inr α)) (finSumFinEquiv (.inr β))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ₀ : ∀ (M : Matrix (Fin χ₀ ⊕ Fin χ₁) (Fin χ₀ ⊕ Fin χ₁) ℂ) α β,
      π₀ (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) α β = M (.inl α) (.inl β) :=
    fun M _ _ ↦ by
      change M (finSumFinEquiv.symm (finSumFinEquiv _)) (finSumFinEquiv.symm (finSumFinEquiv _)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hπ₁ : ∀ (M : Matrix (Fin χ₀ ⊕ Fin χ₁) (Fin χ₀ ⊕ Fin χ₁) ℂ) α β,
      π₁ (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) α β = M (.inr α) (.inr β) :=
    fun M _ _ ↦ by
      change M (finSumFinEquiv.symm (finSumFinEquiv _)) (finSumFinEquiv.symm (finSumFinEquiv _)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨hProj π₀ (fun Y ↦ ⟨(Matrix.fromBlocks Y 0 (0 : Matrix (Fin χ₁) (Fin χ₀) ℂ) 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm, Matrix.ext fun α β ↦ by rw [hπ₀]; rfl⟩)
      (fun r s k l ↦ ?_),
    hProj π₁ (fun Y ↦ ⟨(Matrix.fromBlocks (0 : Matrix (Fin χ₀) (Fin χ₀) ℂ) 0 0 Y).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm, Matrix.ext fun α β ↦ by rw [hπ₁]; rfl⟩)
      (fun r s k l ↦ ?_)⟩
  · rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;> rcases l with l | l
    · exact Submodule.subset_span ⟨(finProdFinEquiv (r, s), finProdFinEquiv (k, l)),
        Matrix.ext fun α β ↦ by rw [hπ₀]; rfl⟩
    all_goals
      suffices π₀ _ = 0 by rw [this]; exact Submodule.zero_mem _
      exact Matrix.ext fun α β ↦ by rw [hπ₀]; rfl
  · rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;> rcases l with l | l
    case inr.inr.inr.inr =>
      exact Submodule.subset_span ⟨(finProdFinEquiv (r, s), finProdFinEquiv (k, l)),
        Matrix.ext fun α β ↦ by rw [hπ₁]; rfl⟩
    all_goals
      suffices π₁ _ = 0 by rw [this]; exact Submodule.zero_mem _
      exact Matrix.ext fun α β ↦ by rw [hπ₁]; rfl

private theorem blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one {r d : ℕ} {χ : Fin r → ℕ}
    {M : ∀ a : Fin r, MPOTensor d (χ a)} (hDim : ∀ a, 0 < χ a)
    (hSpan : WordTupleSpanTop M 1) : BlocksNotGaugePhaseEquiv M := by
  classical
  intro a b hab hdim ⟨X, ζ, _, hX⟩
  let e := (finCongr hdim).symm
  let L : (∀ c : Fin r, Matrix (Fin (χ c)) (Fin (χ c)) ℂ) →ₗ[ℂ]
      Matrix (Fin (χ b)) (Fin (χ b)) ℂ :=
    { toFun := fun Y ↦ Y b - ζ • ((X : Matrix _ _ ℂ) * (Y a).submatrix e e *
        ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ))
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [Pi.add_apply, Matrix.submatrix_add, Matrix.mul_add, Matrix.add_mul, smul_add]
        abel
      map_smul' := fun c Y ↦ by
        simp only [Pi.smul_apply, Matrix.submatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
          smul_comm c ζ, smul_sub, RingHom.id_apply] }
  have hle : Submodule.span ℂ (Set.range (MPSTensor.wordTuple M 1)) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨w, rfl⟩
      have hcast : ∀ {n k : ℕ} (h : n = k) (A : MPOTensor d n) (p : Fin d × Fin d),
          cast (congr_arg (fun t ↦ MPTensor (Fin d × Fin d) (Fin t)) h) A p =
            (A p).submatrix (finCongr h).symm (finCongr h).symm := fun h A p ↦ by subst h; rfl
      have h0 : M b (w 0) = ζ • ((X : Matrix _ _ ℂ) * (M a (w 0)).submatrix e e *
          ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) := by simpa only [hcast hdim] using hX (w 0)
      change L (MPSTensor.wordTuple M 1 w) = 0
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, MPSTensor.wordTuple, List.ofFn_succ,
        List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, h0, sub_self]
  let Y : ∀ c : Fin r, Matrix (Fin (χ c)) (Fin (χ c)) ℂ := fun c ↦ if c = b then 1 else 0
  have hY1 : (1 : Matrix (Fin (χ b)) (Fin (χ b)) ℂ) = 0 := by
    simpa [L, Y, hab] using (hle (hSpan.symm ▸ Submodule.mem_top) : L Y = 0)
  have h10 := congrFun (congrFun hY1 ⟨0, hDim b⟩) ⟨0, hDim b⟩
  simp at h10

end SingleBlockBridge

/-- Bundled single-block (`s = 1`) arbitrary-multiplicity (`m : Fin r → ℕ`, `∀ a, 0 < m a`,
`m unit = 1`) endpoint fusion, exact action, equal raw action L-matrix, dual-endpoint gauge,
unit-block, compressed endpoint normality, and pairwise gauge-phase separation data for
constructing an unblocked active-space weak-Hopf realization on `Fin ((D₀ + D₁) * (D₀ + D₁))`.

Source: GLM23, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`, lines 1584--1692) and
Appendix B (lines 2463--2466); `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
structure MixedActiveMultiplicityFusionData (r d₀ d₁ D₀ D₁ : ℕ) [NeZero D₀] [NeZero D₁] where
  A₀ : MPSTensor d₀ D₀
  A₁ : MPSTensor d₁ D₁
  hInj₀ : Kraus.IsInjective A₀
  hInj₁ : Kraus.IsInjective A₁
  χ₀ : Fin r → ℕ
  χ₁ : Fin r → ℕ
  hDim₀ : ∀ a, 0 < χ₀ a
  hDim₁ : ∀ a, 0 < χ₁ a
  O₀ : ∀ a, MPOTensor d₀ (χ₀ a)
  O₁ : ∀ a, MPOTensor d₁ (χ₁ a)
  hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a))
  hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a))
  N : Fin r → Fin r → Fin r → ℕ
  m : Fin r → ℕ
  hm : ∀ a, 0 < m a
  VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ
  WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ
  VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ
  WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ
  VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ
  WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ
  VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ
  WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ
  hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.fst)
    (fun q ↦ VF₀ a b q.fst q.snd) (fun q ↦ WF₀ a b q.fst q.snd)
  hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.fst)
    (fun q ↦ VF₁ a b q.fst q.snd) (fun q ↦ WF₁ a b q.fst q.snd)
  hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a)
  hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a)
  hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0
  dual : Fin r → Fin r
  dualGauge : ∀ a : Fin r,
    DualEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))
  unit : Fin r
  hχ₀_unit : χ₀ unit = 1
  hχ₁_unit : χ₁ unit = 1
  hm_unit : m unit = 1
  hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0
  hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0
  hVA₀_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₀_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hVA₁_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₁_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hDistinct : BlocksNotGaugePhaseEquiv
    (fun a ↦ mixedEndpointMPO (polarSupportMPO A₀ (O₀ a)) (polarSupportMPO A₁ (O₁ a))
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))

namespace MixedActiveMultiplicityFusionData

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]

section Constructors

variable (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
  (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
  (N : Fin r → Fin r → Fin r → ℕ)
  (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.fst)
    (fun q ↦ VF₀ a b q.fst q.snd) (fun q ↦ WF₀ a b q.fst q.snd))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.fst)
    (fun q ↦ VF₁ a b q.fst q.snd) (fun q ↦ WF₁ a b q.fst q.snd))
  (dual : Fin r → Fin r) (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
  (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
  (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)

section MultiplicityConstructors

variable (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
  (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
  (m : Fin r → ℕ) (hm : ∀ a, 0 < m a)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
  (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a))
  (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a))
  (hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0)
  (hm_unit : m unit = 1)
  (hVA₀_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
  (hWA₀_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
  (hVA₁_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
  (hWA₁_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
  (hDistinct₀ : BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a)))

/-- Construct `MixedActiveMultiplicityFusionData` from compressed left-endpoint separation. -/
def ofLeftEndpointDistinct
    (dualGauge : ∀ a : Fin r, DualEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  ⟨A₀, A₁, hInj₀, hInj₁, χ₀, χ₁, hDim₀, hDim₁, O₀, O₁, hNormPol₀, hNormPol₁, N, m, hm,
    VF₀, WF₀, VF₁, WF₁, VA₀, WA₀, VA₁, WA₁, hF₀, hF₁, hA₀, hA₁, hL, dual, dualGauge,
    unit, hχ₀_unit, hχ₁_unit, hm_unit, hO₀_unit, hO₁_unit, hVA₀_unit, hWA₀_unit, hVA₁_unit,
    hWA₁_unit, (blocksNotGaugePhaseEquiv_mixedEndpointMPO_iff_joint (fun a ↦ polarSupportMPO A₀
      (O₀ a)) (fun a ↦ polarSupportMPO A₁ (O₁ a)) VA₀ VA₁ WA₀ WA₁).mpr
      (blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _ hNormPol₀ hDistinct₀)⟩

/-- Constructive arbitrary-multiplicity constructor from unit-channel `actionLMatrix` alignment.
Source: GLM23, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`, lines 1584--1692) and
`eq:F_symbol2` / `1Fsymbol` (lines 517--552). -/
def ofFusionLMatrix
    (lam₀ lam₁ : ℂ) (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (k_e : ∀ a, Fin (N a (dual a) unit))
    (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
    (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
    (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
    (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
    (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (hIso₀ : ∀ a μ r' β l, VA₀ a μ r' (finProdFinEquiv (β, l)) =
      ρ₀ a * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a μ r' β l, VA₁ a μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ unit)),
      WF₀ a (dual a) unit (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ unit)),
      WF₁ a (dual a) unit (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  let m_e : Fin (m unit) := ⟨0, hm unit⟩
  ofLeftEndpointDistinct A₀ A₁ hInj₀ hInj₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁ N VF₀ WF₀ VF₁ WF₁
    hF₀ hF₁ dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hNormPol₀ hNormPol₁ m hm
    VA₀ WA₀ VA₁ WA₁ hA₀ hA₁ hL hm_unit hVA₀_unit hWA₀_unit hVA₁_unit hWA₁_unit hDistinct₀
    (fun a ↦ dualEndpointGaugeData_of_actionLMatrix (NeZero.pos D₀) (NeZero.pos D₁)
      hlam₀ hlam₁ hGram₀ hGram₁ WF₀ WF₁ VA₀ WA₀ VA₁ WA₁ a (dual a) unit hχ₀_unit hχ₁_unit
      m_e (k_e a) (hA₀ a) (hA₀ (dual a)) (hA₁ a) (hA₁ (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (hρ₀ a) (hκ₀ a) (hρ₁ a) (hκ₁ a) one_ne_zero
      (hIso₀ a) (hIso₁ a) (hWA₀_unit m_e) (hWA₁_unit m_e) (hCap₀ a) (hCap₁ a)
      (fun μ ν ↦ by
        simpa only [one_mul] using
          (congrFun (congrFun (hL a (dual a)) ⟨0, μ, ν⟩) ⟨unit, m_e, k_e a⟩).symm))

end MultiplicityConstructors

section MultOneConstructors

variable (lam₀ lam₁ : ℂ) (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
  (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
  (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
  (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
  (VA₀ : ∀ a, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (WA₀ : ∀ a, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (VA₁ : ∀ a, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₁ : ∀ a, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
  (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin 1 ↦ A₀) (VA₀ a) (WA₀ a))
  (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin 1 ↦ A₁) (VA₁ a) (WA₁ a))
  (hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0)
  (hdual : Function.Involutive dual)
  (hAdj₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual)
  (hAdj₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual)
  (hVA₀_unit : ∀ (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
  (hWA₀_unit : ∀ (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
  (hVA₁_unit : ∀ (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
  (hWA₁_unit : ∀ (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)

private def dualGaugeMultOne (a : Fin r) :
    DualEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a)) :=
  let ⟨hHG₀, hGH₀, hT₀, _⟩ :=
    (hAdj₀.exists_boundaryGauge hdual hNorm₀ hDim₀ a).choose_spec.choose_spec
  let ⟨hHG₁, hGH₁, hT₁, _⟩ :=
    (hAdj₁.exists_boundaryGauge hdual hNorm₁ hDim₁ a).choose_spec.choose_spec
  dualEndpointGaugeData_of_scalarGram_multOne (NeZero.pos D₀) (NeZero.pos D₁) rfl rfl
    hlam₀ hlam₁ hGram₀ hGram₁ (hA₀ a) (hA₀ (dual a)) (hA₁ a) (hA₁ (dual a))
    hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁

/-- Constructive multiplicity-one (`m = 1`) specialization deriving `DualEndpointGaugeData`
from scalar physical Gram matrices and periodic adjoint duality. Source: GLM23, Section 5. -/
def ofScalarGramMultOne
    (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a))) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  ofLeftEndpointDistinct A₀ A₁ hInj₀ hInj₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁ N VF₀ WF₀ VF₁ WF₁
    hF₀ hF₁ dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hNormPol₀ hNormPol₁
    (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) VA₀ WA₀ VA₁ WA₁ hA₀ hA₁ hL rfl
    (fun μ ↦ Fin.eq_zero μ ▸ hVA₀_unit) (fun μ ↦ Fin.eq_zero μ ▸ hWA₀_unit)
    (fun μ ↦ Fin.eq_zero μ ▸ hVA₁_unit) (fun μ ↦ Fin.eq_zero μ ▸ hWA₁_unit)
    hDistinct₀
    (dualGaugeMultOne A₀ A₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁ dual lam₀ lam₁ hlam₀ hlam₁ hGram₀ hGram₁
      hNorm₀ hNorm₁ VA₀ WA₀ VA₁ WA₁ hA₀ hA₁ hdual hAdj₀ hAdj₁)

/-- Constructive multiplicity-one (`m = 1`) specialization from simultaneous one-site spanning
`WordTupleSpanTop M 1`: derives compressed-endpoint normality and pairwise mixed gauge-phase
separation automatically with zero extra hypotheses. Source: GLM23, Section 5 and Appendix B. -/
def ofOneSiteSpan
    (hSpan : WordTupleSpanTop
      (fun a ↦ mixedEndpointMPO (polarSupportMPO A₀ (O₀ a)) (polarSupportMPO A₁ (O₁ a))
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ where
  A₀ := A₀; A₁ := A₁; hInj₀ := hInj₀; hInj₁ := hInj₁
  χ₀ := χ₀; χ₁ := χ₁; hDim₀ := hDim₀; hDim₁ := hDim₁; O₀ := O₀; O₁ := O₁
  hNormPol₀ a :=
    (isNormal_endpoints_of_mixedEndpointMPO_isInjective (hSpan.isInjective_one a)).left
  hNormPol₁ a :=
    (isNormal_endpoints_of_mixedEndpointMPO_isInjective (hSpan.isInjective_one a)).right
  N := N; m := fun _ ↦ 1; hm := fun _ ↦ Nat.one_pos
  VF₀ := VF₀; WF₀ := WF₀; VF₁ := VF₁; WF₁ := WF₁
  VA₀ := VA₀; WA₀ := WA₀; VA₁ := VA₁; WA₁ := WA₁
  hF₀ := hF₀; hF₁ := hF₁; hA₀ := hA₀; hA₁ := hA₁; hL := hL; dual := dual
  dualGauge := dualGaugeMultOne A₀ A₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁ dual lam₀ lam₁ hlam₀ hlam₁
    hGram₀ hGram₁ hNorm₀ hNorm₁ VA₀ WA₀ VA₁ WA₁ hA₀ hA₁ hdual hAdj₀ hAdj₁
  unit := unit; hχ₀_unit := hχ₀_unit; hχ₁_unit := hχ₁_unit; hm_unit := rfl
  hO₀_unit := hO₀_unit; hO₁_unit := hO₁_unit
  hVA₀_unit μ := Fin.eq_zero μ ▸ hVA₀_unit; hWA₀_unit μ := Fin.eq_zero μ ▸ hWA₀_unit
  hVA₁_unit μ := Fin.eq_zero μ ▸ hVA₁_unit; hWA₁_unit μ := Fin.eq_zero μ ▸ hWA₁_unit
  hDistinct := blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one
    (fun a ↦ Nat.add_pos_left (hDim₀ a) _) hSpan

end MultOneConstructors

end Constructors

variable (D : MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁)

/-- Embed single-block `MixedActiveMultiplicityFusionData` into unified `JointMixedFusionData` at
`s = 1`, `w ≡ 1`, on `(polarPosTensor D.A₀, polarPosTensor D.A₁)`. Source: GLM23, Section 5. -/
def toJoint :
    JointMixedFusionData r 1 (D₀ * D₀) (D₁ * D₁) (fun _ ↦ D₀) (fun _ ↦ D₁) where
  A₀ := fun _ ↦ polarPosTensor D.A₀; A₁ := fun _ ↦ polarPosTensor D.A₁
  hSpan₀ := wordTupleSpanTop_one_singleton (isInjective_polarPosTensor D.hInj₀)
  hSpan₁ := wordTupleSpanTop_one_singleton (isInjective_polarPosTensor D.hInj₁)
  hD₀ := fun _ ↦ NeZero.pos D₀; hD₁ := fun _ ↦ NeZero.pos D₁
  χ₀ := D.χ₀; χ₁ := D.χ₁; hDim₀ := D.hDim₀
  O₀ := fun a ↦ polarSupportMPO D.A₀ (D.O₀ a); O₁ := fun a ↦ polarSupportMPO D.A₁ (D.O₁ a)
  hNorm₀ := D.hNormPol₀; hNorm₁ := D.hNormPol₁
  N := D.N; M := fun a _ _ ↦ D.m a; hM_pos := fun a ↦ ⟨0, 0, D.hm a⟩
  VF₀ := D.VF₀; WF₀ := D.WF₀; VF₁ := D.VF₁; WF₁ := D.WF₁
  VA₀ := fun a _ _ ↦ D.VA₀ a; WA₀ := fun a _ _ ↦ D.WA₀ a
  VA₁ := fun a _ _ ↦ D.VA₁ a; WA₁ := fun a _ _ ↦ D.WA₁ a
  hF₀ a b := (D.hF₀ a b).mulTensor_polarSupportMPO D.hInj₀ (D.hA₀ b)
  hF₁ a b := (D.hF₁ a b).mulTensor_polarSupportMPO D.hInj₁ (D.hA₁ b)
  hA₀ a _ := isBiorthogonalDecomposition_sigmaFinOne
    (isBiorthogonalDecomposition_polarSupportMPO (D.hA₀ a))
  hA₁ a _ := isBiorthogonalDecomposition_sigmaFinOne
    (isBiorthogonalDecomposition_polarSupportMPO (D.hA₁ a))
  hL a b x y := by rw [Fin.eq_zero x, Fin.eq_zero y]; exact D.hL a b
  dual := D.dual; unit := D.unit; hχ₀_unit := D.hχ₀_unit; hχ₁_unit := D.hχ₁_unit
  hO₀_unit := polarSupportMPO_identity D.hInj₀ D.hO₀_unit
  hO₁_unit := polarSupportMPO_identity D.hInj₁ D.hO₁_unit
  hM_unit x y := by rw [Fin.eq_zero x, Fin.eq_zero y]; simpa using D.hm_unit
  hVA₀_unit _ := D.hVA₀_unit; hWA₀_unit _ := D.hWA₀_unit
  hVA₁_unit _ := D.hVA₁_unit; hWA₁_unit _ := D.hWA₁_unit
  hDistinct := (blocksNotGaugePhaseEquiv_mixedEndpointMPO_iff_joint
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁).mp D.hDistinct
  w := fun _ ↦ 1; hw := fun _ ↦ zero_lt_one
  dualGauge a :=
    let g := D.dualGauge a
    DualBlockEndpointGaugeData.ofUnweighted g.G₀ g.H₀ g.G₁ g.H₁
      (fun _ _ ↦ g.M₀) (fun _ _ ↦ g.N₀) (fun _ _ ↦ g.M₁) (fun _ _ ↦ g.N₁)
      g.c g.hc g.hGH₀ g.hHG₀ g.hGH₁ g.hHG₁
      (fun u v ↦ by
        rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
        exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ g.hT₀ u v)
      (fun u v ↦ by
        rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
        exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ g.hT₁ u v)
      (fun _ _ ↦ g.hW₀) (fun _ _ ↦ g.hW₁) (fun _ _ ↦ g.hV₀) (fun _ _ ↦ g.hV₁)
      (fun _ _ ↦ g.hMN₀₁) (fun _ _ ↦ g.hMN₁₀)

/-- The active mixed operator tensor for label `a : Fin r`. -/
def activeMixedMPO (a : Fin r) : MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (D.χ₀ a + D.χ₁ a) :=
  mixedEndpointMPO (polarSupportMPO D.A₀ (D.O₀ a)) (polarSupportMPO D.A₁ (D.O₁ a))
    (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)

private theorem activeMixedMPO_eq_toJoint_jointMPO (a : Fin r)
    (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.activeMixedMPO a (i, j) =
      D.toJoint.jointMPO a ((singleBlockJointPhysEquiv D₀ D₁).symm i,
        (singleBlockJointPhysEquiv D₀ D₁).symm j) := by
  have h1 : D.toJoint.jointMPO a = D.toJoint.unweightedMPO a :=
    D.toJoint.jointMPO_eq_unweightedMPO_of_one rfl a
  rw [h1]
  exact mixedEndpointMPO_eq_jointMixedMPO_reindex _ _ _ _ _ _ i j

private theorem evalWord_activeMixedMPO_eq (a : Fin r) (L : ℕ)
    (f : Fin L →
      Fin (jointMixedPhysicalDim (D₀ * D₀) (D₁ * D₁) (fun _ : Fin 1 ↦ D₀) (fun _ : Fin 1 ↦ D₁)) ×
      Fin (jointMixedPhysicalDim (D₀ * D₀) (D₁ * D₁) (fun _ : Fin 1 ↦ D₀) (fun _ : Fin 1 ↦ D₁))) :
    Kraus.evalWord (D.activeMixedMPO a)
        (List.ofFn fun t ↦ (singleBlockJointPhysEquiv D₀ D₁ (f t).fst,
          singleBlockJointPhysEquiv D₀ D₁ (f t).snd)) =
      Kraus.evalWord (D.toJoint.jointMPO a) (List.ofFn f) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [List.ofFn_succ, Kraus.evalWord_cons, D.activeMixedMPO_eq_toJoint_jointMPO a,
      Equiv.symm_apply_apply, Prod.mk.eta, ih (fun t ↦ f t.succ)]
    rfl

/-- Chosen positive simultaneous word-spanning length of `D.activeMixedMPO`. -/
def spanLength : ℕ := D.toJoint.spanLength

/-- Positivity of `D.spanLength`. -/
theorem spanLength_pos : 0 < D.spanLength := D.toJoint.spanLength_pos

/-- Simultaneous full-matrix-algebra word span of `D.activeMixedMPO` at length `D.spanLength`. -/
theorem wordTupleSpanTop : WordTupleSpanTop D.activeMixedMPO D.spanLength := by
  have hS := D.toJoint.wordTupleSpanTop
  let e := singleBlockJointPhysEquiv D₀ D₁
  have hrange : Set.range (MPSTensor.wordTuple D.activeMixedMPO D.spanLength) =
      Set.range (MPSTensor.wordTuple D.toJoint.jointMPO D.spanLength) := by
    ext X; simp only [Set.mem_range]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun t ↦ (e.symm (w t).fst, e.symm (w t).snd), hw ▸ funext fun a ↦ ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨fun t ↦ (e (w t).fst, e (w t).snd), hw ▸ funext fun a ↦ ?_⟩⟩
    · have h := D.evalWord_activeMixedMPO_eq a D.spanLength
        (fun t ↦ (e.symm (w t).fst, e.symm (w t).snd))
      simp only [e, Equiv.apply_symm_apply, Prod.mk.eta] at h
      exact h.symm
    · exact D.evalWord_activeMixedMPO_eq a D.spanLength w
  change Submodule.span ℂ (Set.range (MPSTensor.wordTuple D.activeMixedMPO D.spanLength)) = ⊤
  rw [hrange]; exact hS

/-- Existence of a positive common simultaneous word-spanning length for `D.activeMixedMPO`. -/
theorem exists_positive_wordTupleSpanTop :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop D.activeMixedMPO L :=
  ⟨D.spanLength, D.spanLength_pos, D.wordTupleSpanTop⟩

/-- Boundary star involution on the `s = 1` blocked word pre-bialgebra of `D.toJoint`. -/
abbrev boundaryStar := D.toJoint.boundaryStar

/-- **Unblocked arbitrary-multiplicity active-space `WeakHopfRepresentation`** obtained by
reindexing `D.toJoint.weakHopfRepresentation` along `singleBlockJointPhysEquiv D₀ D₁`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5 and Appendix B. -/
def weakHopfRepresentation :
    WeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((D₀ + D₁) * (D₀ + D₁)) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.toJoint.weakHopfRepresentation.reindexPhysical (singleBlockJointPhysEquiv D₀ D₁)

/-- The operator tensor of `D.weakHopfRepresentation` equals the unblocked active `mixedEndpointMPO`
of the total block-sum endpoint operators with dependent-multiplicity block-sum action maps. -/
theorem weakHopfRepresentation_tensor :
    D.weakHopfRepresentation.tensor =
      mixedEndpointMPO (polarSupportMPO D.A₀ (MPOTensor.blockSum D.O₀))
        (polarSupportMPO D.A₁ (MPOTensor.blockSum D.O₁))
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) := by
  funext ⟨i, j⟩
  have hT := congrFun D.toJoint.weakHopfRepresentation_tensor
    ((singleBlockJointPhysEquiv D₀ D₁).symm i, (singleBlockJointPhysEquiv D₀ D₁).symm j)
  rw [show D.toJoint.w = fun _ ↦ 1 from rfl, jointWeightScale_one, one_smul] at hT
  rw [show D.weakHopfRepresentation.tensor (i, j) = _ from hT]
  dsimp only [toJoint]
  rw [polarSupportMPO_blockSum, polarSupportMPO_blockSum]
  exact (mixedEndpointMPO_eq_jointMixedMPO_reindex _ _ _ _ _ _ i j).symm

/-- Closing the enlarged total block-sum common MPO with `mixedBlockSelector D.χ₀ D.χ₁ a`
recovers the periodic enlarged common operator of individual label `a : Fin r`. -/
theorem mpoWithBoundary_total_mixedBlockSelector (a : Fin r) (N : ℕ) :
    MPOTensor.mpoWithBoundary
        (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
          (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
          (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁))
        (mixedBlockSelector D.χ₀ D.χ₁ a) N =
      MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
        (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N := by
  have hT : arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) =
      fun ik ↦ Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun b ↦ arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ b) (D.O₁ b)
          (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b) ik) := by
    unfold arbitraryPhysicalMixedMPO
    rw [polarSupportMPO_blockSum, polarSupportMPO_blockSum,
      ← reindex_blockDiagonal_mixedEndpointMPO_multiplicity]
    funext ⟨i, j⟩; ext x y
    simp only [changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hx : (mixedBlockSumEquiv D.χ₀ D.χ₁).symm x with ⟨a₀, α₀⟩
    rcases hy : (mixedBlockSumEquiv D.χ₀ D.χ₁).symm y with ⟨b₀, β₀⟩
    by_cases hab : a₀ = b₀
    · subst hab; simp [Matrix.blockDiagonal'_apply_eq, changePhysicalBasis,
        MPOTensor.physicalSlice, Matrix.mul_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  rw [hT]
  exact mpoWithBoundary_mixedBlockSelector (fun b ↦ arbitraryPhysicalMixedMPO D.A₀ D.A₁
    (D.O₀ b) (D.O₁ b) (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b)) a N

/-- Exact block-sum action decomposition at the left endpoint for total multiplicity `∑ a, m a`. -/
theorem act_blockSum₀ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₀) D.A₀)
      (fun _ : Fin (∑ a, D.m a) ↦ D.A₀)
      (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicitySynthesis D.WA₀) :=
  isBiorthogonalDecomposition_actTensor_blockSum_multiplicity D.O₀ D.A₀ D.VA₀ D.WA₀ D.hA₀

/-- Exact block-sum action decomposition at the right endpoint for total multiplicity `∑ a, m a`. -/
theorem act_blockSum₁ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₁) D.A₁)
      (fun _ : Fin (∑ a, D.m a) ↦ D.A₁)
      (blockSumMultiplicityAnalysis D.VA₁) (blockSumMultiplicitySynthesis D.WA₁) :=
  isBiorthogonalDecomposition_actTensor_blockSum_multiplicity D.O₁ D.A₁ D.VA₁ D.WA₁ D.hA₁

/-! ### Completed enlarged parent path and nonunital enlarged lift -/

/-- Completed enlarged weak-Hopf parent equals `arbitraryPhysicalMixedInteraction` on `[0, 1]`. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  arbitraryPhysicalMixedWeakHopfParent_eq D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Continuity of the arbitrary-multiplicity completed enlarged weak-Hopf parent on `[0, 1]`. -/
theorem continuousOn_completedParent :
    ContinuousOn (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor

/-- Positive semidefiniteness of the completed enlarged parent on `[0, 1]`. -/
theorem completedParent_posSemidef {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ).PosSemidef :=
  arbitraryPhysicalMixedWeakHopfParent_posSemidef D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Periodic commutation with the total block-sum common MPO at every `N ≥ 2`, `γ ∈ [0, 1]`. -/
theorem hamiltonian_completedParent_commute_total {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁)) N) :=
  hamiltonian_arbitraryPhysicalMixedWeakHopfParent_commute D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor hγ hN

/-- Periodic commutation with every individual label `a : Fin r` common MPO at `N ≥ 2`. -/
theorem hamiltonian_completedParent_commute_label {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
        (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩; rw [D.completedParent_eq hγ]
  exact hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_dual_gauge D.A₀ D.A₁
    D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁ D.hInj₀ D.hInj₁ D.hA₀ D.hA₁ D.dualGauge hγ hN a

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) above `0` at all periodic lengths `N ≥ 2`. -/
theorem exists_uniform_completedParent_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
        0 δ :=
  exists_uniform_arbitraryPhysicalMixedWeakHopfParent_gap D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor

/-- Constructive enlarged-space `NonunitalWeakHopfRepresentation` from active fusion data. -/
def enlargedNonunitalWeakHopfRep :
    NonunitalWeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep d₀ d₁ D₀ D₁ D.weakHopfRepresentation

/-- Operator tensor of `D.enlargedNonunitalWeakHopfRep` equals `arbitraryPhysicalMixedMPO`. -/
theorem enlargedNonunitalWeakHopfRep_tensor :
    D.enlargedNonunitalWeakHopfRep.tensor =
      arbitraryPhysicalMixedMPO D.A₀ D.A₁ (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep_tensor
    D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation D.weakHopfRepresentation_tensor

/-- Completed nonunital average recovers `arbitraryPhysicalMixedInteraction` on `[0, 1]`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
        (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ) =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  MPSTensor.MPOSymmetry.enlargedNonunitalWeakHopfRep_completedParent_eq D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor hγ

/-- Periodic commutation of the completed nonunital parent with `mpo ...tensor N` at `N ≥ 2`. -/
theorem hamiltonian_enlargedNonunitalWeakHopfRep_commute_total
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ))).hamiltonian
      (MPOTensor.mpo D.enlargedNonunitalWeakHopfRep.tensor N) :=
  MPSTensor.MPOSymmetry.hamiltonian_enlargedNonunitalWeakHopfRep_commute D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor hγ hN

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) of the completed nonunital parent at `N ≥ 2`. -/
theorem exists_uniform_enlargedNonunitalWeakHopfRep_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (D.enlargedNonunitalWeakHopfRep.completedParentMatrix 2
          (arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ))).hamiltonian 0 δ :=
  MPSTensor.MPOSymmetry.exists_uniform_enlargedNonunitalWeakHopfRep_gap D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor

/-! ### Böhm–Nill–Szlachányi C*-weak-Hopf axioms via `D.toJoint` -/

/-- Both weak-unit comultiplication laws on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem weakUnit_comul : IsWeakUnitComul D.boundaryStar := D.toJoint.weakUnit_comul

/-- Genuine non-unitality `Δ(1) ≠ 1 ⊗ 1` on `PreBialgebraDual D.boundaryStar` (unconditional). -/
theorem comul_one_ne_tmul :
    Coalgebra.comul (R := ℂ) (1 : PreBialgebraDual D.boundaryStar) ≠ 1 ⊗ₜ[ℂ] 1 :=
  D.toJoint.comul_one_ne_tmul

/-- Unconditional C\*-positivity `star f * f = 0 → f = 0` on `PreBialgebraDual D.boundaryStar`. -/
theorem cstar_positivity (f : PreBialgebraDual D.boundaryStar) (hf : star f * f = 0) : f = 0 :=
  D.toJoint.cstar_positivity f hf

/-- Both weak-counit multiplication laws under complete endpoint fusion. -/
theorem weakCounit_mul_of_completeFusion
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1) :
    IsWeakCounitMul D.boundaryStar :=
  D.toJoint.weakCounit_mul_of_completeFusion hComp₀ hComp₁

/-- Both weak-counit multiplication laws when endpoint fusion dimensions match. -/
theorem weakCounit_mul_of_fusionDim_eq
    (hCard₀ : ∀ a b, ∑ c, D.N a b c * D.χ₀ c = D.χ₀ a * D.χ₀ b)
    (hCard₁ : ∀ a b, ∑ c, D.N a b c * D.χ₁ c = D.χ₁ a * D.χ₁ b) :
    IsWeakCounitMul D.boundaryStar :=
  D.toJoint.weakCounit_mul_of_fusionDim_eq hCard₀ hCard₁

/-- Unconditional coalgebra anti-homomorphism, `T(1) = 1`, `(* ∘ T)² = id`, and integral laws. -/
theorem pullThrough_and_integral_unconditional :
    let T := D.weakHopfRepresentation.pullThrough; let Ω := D.weakHopfRepresentation.integral
    let Δ := Coalgebra.comul (R := ℂ) (A := PreBialgebraDual D.boundaryStar)
    let ε := Coalgebra.counit (R := ℂ) (A := PreBialgebraDual D.boundaryStar)
    (∀ f, Δ (T f) = TensorProduct.comm ℂ _ _ (TensorProduct.map T T (Δ f))) ∧
    (∀ f, ε (T f) = ε f) ∧ T 1 = 1 ∧ (∀ f, star (T (star (T f))) = f) ∧
    (TensorProduct.comm ℂ _ _ (Δ Ω) = Δ Ω) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map LinearMap.id T (Δ Ω)) = 1) ∧
    (LinearMap.mul' ℂ _ (TensorProduct.map T LinearMap.id (Δ Ω)) = 1) :=
  D.toJoint.pullThrough_and_integral_unconditional

private theorem physicalAdjointTensor_activeMixedMPO_eq (a : Fin r)
    (i j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    physicalAdjointTensor (D.activeMixedMPO a) (i, j) =
      physicalAdjointTensor (D.toJoint.jointMPO a)
        ((singleBlockJointPhysEquiv D₀ D₁).symm i, (singleBlockJointPhysEquiv D₀ D₁).symm j) := by
  ext α β
  rw [MPOTensor.physicalAdjointTensor_apply, D.activeMixedMPO_eq_toJoint_jointMPO]
  rfl

private theorem jointAdj_of_activeAdj
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ) (a : Fin r) (p q) :
    let U' : ∀ a, Matrix (Fin (D.toJoint.χ₀ a + D.toJoint.χ₁ a))
      (Fin (D.toJoint.χ₀ (D.toJoint.dual a) + D.toJoint.χ₁ (D.toJoint.dual a))) ℂ := U
    physicalAdjointTensor (D.toJoint.jointMPO a) (p, q) =
      U' a * D.toJoint.jointMPO (D.toJoint.dual a) (p, q) * (U' a)ᴴ := by
  intro U'
  let e := singleBlockJointPhysEquiv D₀ D₁
  have h := hAdjU a (e p) (e q)
  rw [D.physicalAdjointTensor_activeMixedMPO_eq, D.activeMixedMPO_eq_toJoint_jointMPO] at h
  simp only [e, Equiv.symm_apply_apply] at h
  exact h

/-- Involutivity, `*`-commutation, and algebra anti-homomorphism of `T`. -/
theorem pullThrough_star_involutive_and_mul
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ) :
    let T := D.weakHopfRepresentation.pullThrough
    (∀ f, T (T f) = f) ∧ (∀ f, T (star f) = star (T f)) ∧ (∀ f g, T (f * g) = T g * T f) :=
  D.toJoint.pullThrough_star_involutive_and_mul U hUnit (D.jointAdj_of_activeAdj U hAdjU)
    hIsoF₀ hIsoF₁

/-- Third Böhm--Nill--Szlachányi antipode axiom from blocked-word sector column-isometry alone. -/
theorem thirdAntipode_of_isJointWordColIsometry
    (hCol : IsJointWordColIsometry D.toJoint.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.toJoint.jointMPO a).blockOp D.toJoint.spanLength))
    (f : PreBialgebraDual D.boundaryStar) :
    mul₃ _ (TensorProduct.map (TensorProduct.map D.weakHopfRepresentation.pullThrough LinearMap.id)
      D.weakHopfRepresentation.pullThrough (comul₂ _ f)) =
      D.weakHopfRepresentation.pullThrough f :=
  D.toJoint.thirdAntipode_of_isJointWordColIsometry hCol f

/-- Unitary endpoint gauges and unit-modulus coupling phases in `D.dualGauge` give unitary `U`. -/
theorem dualGauge_unitaryBondGauge
    (hUnit₀ : ∀ a, (D.dualGauge a).H₀ = ((D.dualGauge a).G₀)ᴴ)
    (hUnit₁ : ∀ a, (D.dualGauge a).H₁ = ((D.dualGauge a).G₁)ᴴ)
    (hUnitC : ∀ a, ((D.dualGauge a).c)⁻¹ = star (D.dualGauge a).c) :
    let U := fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c
    (∀ a, (U a)ᴴ * U a = 1) ∧ (∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ) := by
  have h := D.toJoint.dualGauge_unitaryBondGauge hUnit₀ hUnit₁ hUnitC
  refine ⟨h.left, fun a i k ↦ ?_⟩
  have h' := h.right a ((singleBlockJointPhysEquiv D₀ D₁).symm i)
    ((singleBlockJointPhysEquiv D₀ D₁).symm k)
  rw [D.physicalAdjointTensor_activeMixedMPO_eq, D.activeMixedMPO_eq_toJoint_jointMPO]
  exact h'

/-- Full Böhm--Nill--Szlachányi C\*-weak-Hopf axioms on `PreBialgebraDual D.boundaryStar`. -/
theorem weakHopfAxioms
    (hComp₀ : ∀ a b, ∑ c, ∑ μ, D.WF₀ a b c μ * D.VF₀ a b c μ = 1)
    (hComp₁ : ∀ a b, ∑ c, ∑ μ, D.WF₁ a b c μ * D.VF₁ a b c μ = 1)
    (U : ∀ a, Matrix (Fin (D.χ₀ a + D.χ₁ a)) (Fin (D.χ₀ (D.dual a) + D.χ₁ (D.dual a))) ℂ)
    (hUnit : ∀ a, (U a)ᴴ * U a = 1)
    (hAdjU : ∀ a i k, physicalAdjointTensor (D.activeMixedMPO a) (i, k) =
      U a * D.activeMixedMPO (D.dual a) (i, k) * (U a)ᴴ)
    (hIsoF₀ : ∀ a b c μ, D.VF₀ a b c μ = (D.WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, D.VF₁ a b c μ = (D.WF₁ a b c μ)ᴴ)
    (hRow : IsJointWordRowIsometry D.toJoint.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.toJoint.jointMPO a).blockOp D.toJoint.spanLength))
    (hCol : IsJointWordColIsometry D.toJoint.spanLength_pos (mixedSectorProj D.χ₀ D.χ₁)
      (fun a ↦ (D.toJoint.jointMPO a).blockOp D.toJoint.spanLength)) :
    IsBNSWeakHopfData D.boundaryStar D.weakHopfRepresentation.pullThrough
      D.weakHopfRepresentation.integral :=
  D.toJoint.weakHopfAxioms hComp₀ hComp₁ U hUnit (D.jointAdj_of_activeAdj U hAdjU)
    hIsoF₀ hIsoF₁ hRow hCol

end MixedActiveMultiplicityFusionData

end MPSTensor.MPOSymmetry
