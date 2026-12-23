/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockSpectralContinuity

/-!
# Anti-translation-invariant domain-wall states and half-ring energy limits

Constructs the domain-wall trial state `domainWallState A₁ A₂ X Y m` on an even ring of length
`2m`, proves the spectral-gap lower bound for its anti-translation-invariant part
`Ψ = Φ - T_{2m}^m Φ`, and establishes the exact `m → ∞` limits of the bulk energy density and the
half-ring energy `halfRingEnergy`.

## Main definitions and theorems

1. `conjLM`, `bondTransfer`, `domainWallState`, `halfRingEnergy`: transfer-matrix building blocks
   and the even-ring domain-wall state `Φ_{2m}(w₁, w₂) = Tr(A₁^{w₁} X A₂^{w₂} Y)`.
2. `inner_domainWallState` and `sitePermOp_halfRotate_mulVec_domainWallState`: transfer-matrix trace
   formula for domain-wall overlaps and exact half-ring rotation equivariance.
3. `gap_mul_norm_sq_domainWall_anti_le`: orthogonality of `Ψ = Φ - T_{2m}^m Φ` to every periodic
   multi-block ground space yields `Δ ‖Ψ‖² ≤ 4 Re ⟨Φ, (H_{2m} - E_{2m}) Φ⟩`.
4. `inner_domainWallState_hamiltonian_eq_add`: half-ring symmetry reduces the total energy to
   `halfRingEnergy A₁ A₂ X Y h m + halfRingEnergy A₂ A₁ Y X h m`.
5. `tendsto_two_mul_energyDensity_sub_groundEnergy`: asymptotic bulk energy density identity
   `2m Tr(σ W₁(1)) - E(2m) → 0`.
6. `tendsto_halfRingEnergy`: exact `m → ∞` limit of the shifted half-ring energy as one cut-bond
   term plus two geometric series in `Kraus.mapLM B₁ ^ a - unitalStationaryProj σ₁`.

Source: Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F & Appendix C;
Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal
open scoped Matrix.Norms.Operator

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Conjugation superoperators, bond transfer maps, and domain-wall states -/

/-- The rectangular matrix conjugation linear map `Z ↦ A * Z * Bᴴ`. -/
def conjLM {p q r s : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin q) (Fin s) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin r) ℂ where
  toFun Z := A * Z * Bᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

private theorem conjLM_comp {p q r s t u : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin s) ℂ)
    (C : Matrix (Fin q) (Fin t) ℂ) (D : Matrix (Fin s) (Fin u) ℂ) :
    (conjLM A B).comp (conjLM C D) = conjLM (A * C) (B * D) := by
  ext Z i j; simp [conjLM, Matrix.mul_assoc, Matrix.conjTranspose_mul]

private theorem comp_finsetSum {ι M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [AddCommMonoid M₃] [Module ℂ M₁] [Module ℂ M₂] [Module ℂ M₃]
    (f : M₂ →ₗ[ℂ] M₃) (s : Finset ι) (g : ι → M₁ →ₗ[ℂ] M₂) :
    f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  ext x; simp [map_sum]

private theorem finsetSum_comp {ι M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [AddCommMonoid M₃] [Module ℂ M₁] [Module ℂ M₂] [Module ℂ M₃]
    (s : Finset ι) (f : ι → M₂ →ₗ[ℂ] M₃) (g : M₁ →ₗ[ℂ] M₂) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  ext x; simp

private theorem trace_conjLM {l k : ℕ}
    (A : Matrix (Fin l) (Fin l) ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin l) (Fin k) ℂ) (conjLM A B) =
      star (Matrix.trace B) * Matrix.trace A := by
  rw [Matrix.linearMap_trace_eq_sum_apply_single]
  simp only [conjLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.entry_mul_single_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    mul_comm (A i i) (star (B j j))

private theorem sum_conjLM_evalWord {d l k : ℕ} (A : MPSTensor d l) (B : MPSTensor d k) :
    ∀ r : ℕ, (∑ w : Fin r → Fin d, conjLM (Kraus.evalWord A (List.ofFn w))
        (Kraus.evalWord B (List.ofFn w))) = Kraus.mixedMapLM A B ^ r
  | 0 => by ext Z i j; simp [conjLM, Kraus.evalWord_nil]
  | r + 1 => by
    rw [pow_succ', ← sum_conjLM_evalWord A B r]
    let e : (Fin (r + 1) → Fin d) ≃ Fin d × (Fin r → Fin d) :=
      (Fin.consEquiv (fun _ ↦ Fin d)).symm
    rw [Fintype.sum_equiv e _ (fun p ↦ conjLM (Kraus.evalWord A (List.ofFn (Fin.cons p.1 p.2)))
        (Kraus.evalWord B (List.ofFn (Fin.cons p.1 p.2)))) (fun w ↦ by
      simp [e, Fin.consEquiv]), Fintype.sum_prod_type]
    have hstep : ∀ (a : Fin d) (w : Fin r → Fin d),
        conjLM (Kraus.evalWord A (List.ofFn (Fin.cons a w)))
          (Kraus.evalWord B (List.ofFn (Fin.cons a w))) =
        (conjLM (A a) (B a)).comp
          (conjLM (Kraus.evalWord A (List.ofFn w)) (Kraus.evalWord B (List.ofFn w))) :=
      fun a w ↦ by simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Kraus.evalWord_cons,
        conjLM_comp]
    simp_rw [hstep, ← comp_finsetSum, ← finsetSum_comp]
    congr 1; ext Z i j; simp [conjLM, Kraus.mixedMapLM_apply, Matrix.mul_assoc]

/-- Two-site dressed transfer operator for a nearest-neighbour operator `h` acting across a bond
dressed by a matrix `M : Matrix (Fin k₁) (Fin k₂) ℂ` between MPS tensors `A` and `B`. -/
def bondTransfer {d k₁ k₂ : ℕ} (A : MPSTensor d k₁) (B : MPSTensor d k₂)
    (M : Matrix (Fin k₁) (Fin k₂) ℂ) (h : MPOTensor.ChainOperator d 2) :
    Matrix (Fin k₂) (Fin k₂) ℂ →ₗ[ℂ] Matrix (Fin k₁) (Fin k₁) ℂ :=
  ∑ σ : Fin 2 → Fin d, ∑ τ : Fin 2 → Fin d,
    h σ τ • conjLM (A (τ 0) * M * B (τ 1)) (A (σ 0) * M * B (σ 1))

/-- Dressing a single-block bond transfer by `1` recovers `physicalObservableTransfer`. -/
theorem bondTransfer_one_eq_physicalObservableTransfer {d k : ℕ}
    (A : MPSTensor d k) (h : MPOTensor.ChainOperator d 2) :
    bondTransfer A A 1 h = physicalObservableTransfer A 2 h := by
  ext Z i j
  simp only [bondTransfer, physicalObservableTransfer_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, conjLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one,
    List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil, Fin.succ_zero_eq_one,
    Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]

/-- Domain-wall MPS vector on an even ring of length `2m` interpolating between `A₁` on the first
`m` sites and `A₂` on the second `m` sites via boundary matrices `X` and `Y`. -/
def domainWallState {d k₁ k₂ : ℕ} (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ) (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + m) → Fin d) :=
  WithLp.toLp 2 fun σ ↦
    Matrix.trace (Kraus.evalWord A₁ (List.ofFn fun i : Fin m ↦ σ ⟨i.val, by omega⟩) * X *
      Kraus.evalWord A₂ (List.ofFn fun i : Fin m ↦ σ ⟨m + i.val, by omega⟩) * Y)

/-- Sum of nearest-neighbour bond expectation values on the first half `0 ≤ j < m` of the ring
`2m` in the domain-wall state `domainWallState A₁ A₂ X Y m`. -/
def halfRingEnergy {d k₁ k₂ : ℕ} (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (h : MPOTensor.ChainOperator d 2) (m : ℕ) [NeZero (m + m)] : ℂ :=
  ∑ j : Fin m, ⟪domainWallState A₁ A₂ X Y m,
    Matrix.toEuclideanLin ((Interaction.translationInvariant (m + m) h).term ⟨j.val, by omega⟩)
      (domainWallState A₁ A₂ X Y m)⟫_ℂ

private def splitCfgEquiv (d m : ℕ) :
    (Fin (m + m) → Fin d) ≃ (Fin m → Fin d) × (Fin m → Fin d) :=
  (Equiv.piCongrLeft (fun _ ↦ Fin d) finSumFinEquiv).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin d))

/-- Transfer-matrix trace formula for the inner product of two even-ring domain-wall states. -/
theorem inner_domainWallState {d k₁ k₂ l₁ l₂ : ℕ}
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (B₁ : MPSTensor d l₁) (B₂ : MPSTensor d l₂)
    (X' : Matrix (Fin l₁) (Fin l₂) ℂ) (Y' : Matrix (Fin l₂) (Fin l₁) ℂ) (m : ℕ) :
    ⟪domainWallState A₁ A₂ X Y m, domainWallState B₁ B₂ X' Y' m⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin l₁) (Fin k₁) ℂ)
        ((Kraus.mixedMapLM B₁ A₁ ^ m).comp ((conjLM X' X).comp
          ((Kraus.mixedMapLM B₂ A₂ ^ m).comp (conjLM Y' Y)))) := by
  simp only [PiLp.inner_apply, domainWallState, RCLike.inner_apply, ← Complex.star_def]
  refine (Fintype.sum_equiv (splitCfgEquiv d m) _ (fun p ↦
      Matrix.trace (Kraus.evalWord B₁ (List.ofFn p.1) * X' *
        Kraus.evalWord B₂ (List.ofFn p.2) * Y') *
      star (Matrix.trace (Kraus.evalWord A₁ (List.ofFn p.1) * X *
        Kraus.evalWord A₂ (List.ofFn p.2) * Y))) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (w₁ w₂ : Fin m → Fin d),
      Matrix.trace (Kraus.evalWord B₁ (List.ofFn w₁) * X' *
          Kraus.evalWord B₂ (List.ofFn w₂) * Y') *
        star (Matrix.trace (Kraus.evalWord A₁ (List.ofFn w₁) * X *
          Kraus.evalWord A₂ (List.ofFn w₂) * Y)) =
      LinearMap.trace ℂ (Matrix (Fin l₁) (Fin k₁) ℂ)
        ((conjLM (Kraus.evalWord B₁ (List.ofFn w₁)) (Kraus.evalWord A₁ (List.ofFn w₁))).comp
          ((conjLM X' X).comp
            ((conjLM (Kraus.evalWord B₂ (List.ofFn w₂)) (Kraus.evalWord A₂ (List.ofFn w₂))).comp
              (conjLM Y' Y)))) := fun w₁ w₂ ↦ by
    rw [mul_comm, ← trace_conjLM, conjLM_comp, conjLM_comp, conjLM_comp]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm, ← map_sum, ← comp_finsetSum, ← finsetSum_comp, sum_conjLM_evalWord]

private theorem finRotate_pow_apply {N : ℕ} [NeZero N] (k : ℕ) (i : Fin N) :
    ((finRotate N) ^ k) i = i + Fin.ofNat N k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => exact Fin.elim0 i
    | succ N =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih, add_assoc]
      congr 1; apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

private theorem inner_toEuclideanLin_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    ⟪Matrix.toEuclideanLin Mᴴ u, v⟫_ℂ = ⟪u, Matrix.toEuclideanLin M v⟫_ℂ := by
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ u, v⟫_ℂ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) M v⟫_ℂ
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) Mᴴ = star (Matrix.toEuclideanCLM (𝕜 := ℂ) M) :=
    (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ)).map_star' M
  rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Half-ring rotation swaps the two halves `(A₁, X)` and `(A₂, Y)` of `domainWallState`. -/
theorem sitePermOp_halfRotate_mulVec_domainWallState {d k₁ k₂ : ℕ}
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ) (m : ℕ) :
    Matrix.toEuclideanLin (sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m))
      (domainWallState A₁ A₂ X Y m) = domainWallState A₂ A₁ Y X m := by
  cases m with
  | zero =>
    apply PiLp.ext; intro σ
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sitePermOp_mulVec, domainWallState,
      List.ofFn_zero, Kraus.evalWord_nil, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.trace_mul_comm X Y
  | succ m =>
    have : NeZero (m + 1 + (m + 1)) := ⟨by omega⟩
    apply PiLp.ext; intro σ
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sitePermOp_mulVec, domainWallState]
    have h1 : (fun i : Fin (m + 1) ↦
        (σ ∘ ((finRotate (m + 1 + (m + 1))) ^ (m + 1))) ⟨i.val, by omega⟩) =
        fun i : Fin (m + 1) ↦ σ ⟨m + 1 + i.val, by omega⟩ := by
      funext i; dsimp only [Function.comp_apply]; congr 1
      rw [finRotate_pow_apply]; apply Fin.ext
      have hm1 : (m + 1) % (m + 1 + (m + 1)) = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i.val + (m + 1)) % (m + 1 + (m + 1)) = i.val + (m + 1) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, Fin.val_ofNat, hm1, hm2]; omega
    have h2 : (fun i : Fin (m + 1) ↦
        (σ ∘ ((finRotate (m + 1 + (m + 1))) ^ (m + 1))) ⟨m + 1 + i.val, by omega⟩) =
        fun i : Fin (m + 1) ↦ σ ⟨i.val, by omega⟩ := by
      funext i; dsimp only [Function.comp_apply]; congr 1
      rw [finRotate_pow_apply]; apply Fin.ext
      have hm1 : (m + 1) % (m + 1 + (m + 1)) = m + 1 := Nat.mod_eq_of_lt (by omega)
      have hlt : i.val < m + 1 + (m + 1) := by omega
      simp only [Fin.val_add, Fin.val_ofNat, hm1]
      rw [show m + 1 + i.val + (m + 1) = i.val + (m + 1 + (m + 1)) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt]
    change Matrix.trace (Kraus.evalWord A₁ (List.ofFn (fun i : Fin (m + 1) ↦
        (σ ∘ ((finRotate (m + 1 + (m + 1))) ^ (m + 1))) ⟨i.val, by omega⟩)) * X *
      Kraus.evalWord A₂ (List.ofFn (fun i : Fin (m + 1) ↦
        (σ ∘ ((finRotate (m + 1 + (m + 1))) ^ (m + 1))) ⟨m + 1 + i.val, by omega⟩)) * Y) = _
    rw [h1, h2]
    have hassoc : ∀ (M₁ : Matrix (Fin k₁) (Fin k₁) ℂ) (M₂ : Matrix (Fin k₂) (Fin k₂) ℂ),
        Matrix.trace (M₁ * X * M₂ * Y) = Matrix.trace (M₂ * Y * M₁ * X) := fun M₁ M₂ ↦ by
      rw [show M₁ * X * M₂ * Y = (M₁ * X) * (M₂ * Y) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    exact hassoc _ _

/-- Periodic MPS vectors are invariant under every cyclic site rotation. -/
theorem sitePermOp_finRotate_mulVec_mpvState {d D N : ℕ}
    (A : MPSTensor d D) (r : ℕ) :
    Matrix.toEuclideanLin (sitePermOp (α := Fin d) ((finRotate N) ^ r)) (mpvState A N) =
      mpvState A N := by
  have hone : Matrix.toEuclideanLin (sitePermOp (α := Fin d) (finRotate N)) (mpvState A N) =
      mpvState A N := by
    apply PiLp.ext; intro σ
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sitePermOp_mulVec, mpvState_apply]
    cases N with
    | zero => simp
    | succ N =>
      have hlist : List.ofFn (σ ∘ finRotate (N + 1)) = (List.ofFn σ).rotate 1 := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_rotate, List.length_ofFn]
        congr 1; apply Fin.ext; simp [Fin.val_add]
      simp only [mpv_eq, coeff_eq, hlist]
      cases h : List.ofFn σ with
      | nil => simp
      | cons a tl =>
        rw [List.rotate_cons_succ, List.rotate_zero, Kraus.evalWord_append, Kraus.evalWord_cons,
          Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.trace_mul_comm]
  induction r with
  | zero => simp [pow_zero, sitePermOp_one]
  | succ r ih =>
    rw [pow_succ, ← sitePermOp_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
    change Matrix.toEuclideanLin (sitePermOp (finRotate N ^ r))
      (Matrix.toEuclideanLin (sitePermOp (finRotate N)) (mpvState A N)) = mpvState A N
    rw [hone, ih]

private theorem sitePermOp_halfRotate_invol (d m : ℕ) :
    let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
    T * T = 1 ∧ Tᴴ = T := by
  have hsq : ((finRotate (m + m)) ^ m) * ((finRotate (m + m)) ^ m) = 1 := by
    cases m with
    | zero => simp
    | succ m =>
      have : NeZero (m + 1 + (m + 1)) := ⟨by omega⟩
      ext i; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, finRotate_pow_apply]
      simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
      rw [show i.val + (m + 1) + (m + 1) = i.val + (m + 1 + (m + 1)) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  refine ⟨by rw [sitePermOp_mul, hsq, sitePermOp_one], ?_⟩
  rw [conjTranspose_sitePermOp]; exact congrArg sitePermOp (inv_eq_of_mul_eq_one_right hsq)

private theorem sitePermOp_halfRotate_comm_hamiltonian {d m : ℕ} [NeZero (m + m)]
    (h : MPOTensor.ChainOperator d 2) :
    let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
    let H := (Interaction.translationInvariant (m + m) h).hamiltonian
    T * H * Tᴴ = H := by
  have hpow : ∀ r : ℕ, sitePermOp (α := Fin d) ((finRotate (m + m)) ^ r) *
      (Interaction.translationInvariant (m + m) h).hamiltonian *
      (sitePermOp (α := Fin d) ((finRotate (m + m)) ^ r))ᴴ =
      (Interaction.translationInvariant (m + m) h).hamiltonian := fun r ↦ by
    induction r with
    | zero => simp [sitePermOp_one]
    | succ r ih =>
      rw [pow_succ', ← sitePermOp_mul, Matrix.conjTranspose_mul]
      calc sitePermOp (finRotate (m + m)) * sitePermOp (finRotate (m + m) ^ r) *
            (Interaction.translationInvariant (m + m) h).hamiltonian *
            ((sitePermOp (finRotate (m + m) ^ r))ᴴ * (sitePermOp (finRotate (m + m)))ᴴ)
          = sitePermOp (finRotate (m + m)) *
              (sitePermOp (finRotate (m + m) ^ r) *
                (Interaction.translationInvariant (m + m) h).hamiltonian *
                (sitePermOp (finRotate (m + m) ^ r))ᴴ) *
              (sitePermOp (finRotate (m + m)))ᴴ := by simp only [Matrix.mul_assoc]
        _ = (Interaction.translationInvariant (m + m) h).hamiltonian := by
            rw [ih]
            exact Interaction.sitePermOp_finRotate_mul_hamiltonian_translationInvariant
              (N := m + m) (h := h)
  exact hpow m

/-! ### Anti-translation-invariant spectral-gap lower bound -/

/-- **Gap lower bound for the anti-translation-invariant domain-wall state:** because every
periodic multi-block MPS is invariant under the half-ring shift `T = T_{2m}^m`, the antisymmetric
state `Ψ = Φ - T Φ` is orthogonal to the ground space, giving
`Δ * ‖Ψ‖² ≤ 4 * Re ⟨Φ, (H_{2m} - E_{2m}) Φ⟩`. -/
theorem gap_mul_norm_sq_domainWall_anti_le {d s k₁ k₂ : ℕ} {D : Fin s → ℕ}
    {h : MPOTensor.ChainOperator d 2} (hHerm : h.IsHermitian)
    {m : ℕ} [NeZero (m + m)] {E Δ : ℝ} (hΔ : 0 < Δ)
    {B : ∀ x : Fin s, MPSTensor d (D x)}
    (hGap : IsGapped (Interaction.translationInvariant (m + m) h).hamiltonian E Δ)
    (hRange : ManyBody.groundSpace (Interaction.translationInvariant (m + m) h).hamiltonian E =
      (blockPeriodicMpvMapES B (m + m)).range)
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ) :
    let Φ := domainWallState A₁ A₂ X Y m
    let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
    let Ψ := Φ - Matrix.toEuclideanLin T Φ
    let H := (Interaction.translationInvariant (m + m) h).hamiltonian
    Δ * ‖Ψ‖ ^ 2 ≤ 4 * (⟪Φ, Matrix.toEuclideanLin (H - (E : ℂ) • 1) Φ⟫_ℂ).re := by
  intro Φ T Ψ H
  obtain ⟨hTsq, hTH⟩ := sitePermOp_halfRotate_invol d m
  have hH : H.IsHermitian :=
    Interaction.isHermitian_hamiltonian (Interaction.isHermitian_translationInvariant_term hHerm)
  have hT_selfAdj : ∀ u v : EuclideanSpace ℂ (Cfg d (m + m)),
      ⟪Matrix.toEuclideanLin T u, v⟫_ℂ = ⟪u, Matrix.toEuclideanLin T v⟫_ℂ := fun u v ↦ by
    have h := inner_toEuclideanLin_conjTranspose T u v
    rwa [hTH] at h
  have hT_Psi : Matrix.toEuclideanLin T Ψ = -Ψ := by
    have hTT : Matrix.toEuclideanLin T (Matrix.toEuclideanLin T Φ) = Φ := by
      rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hTsq,
        Matrix.toLpLin_one, LinearMap.id_apply]
    simp only [Ψ, map_sub, hTT, neg_sub]
  have hOrth : ∀ v ∈ ManyBody.groundSpace H E, ⟪v, Ψ⟫_ℂ = 0 := by
    intro v hv; rw [hRange] at hv; obtain ⟨c, rfl⟩ := hv
    have hTv : Matrix.toEuclideanLin T ((blockPeriodicMpvMapES B (m + m)) c) =
        (blockPeriodicMpvMapES B (m + m)) c := by
      have hsum : (blockPeriodicMpvMapES B (m + m)) c =
          ∑ x : Fin s, c x • mpvState (B x) (m + m) := by
        apply PiLp.ext; intro σ; change (blockPeriodicMpvMapES B (m + m) c) σ = _
        rw [blockPeriodicMpvMapES_apply]; simp [mpvState_apply]
      rw [hsum, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [map_smul, sitePermOp_finRotate_mulVec_mpvState]
    have hneg : ⟪(blockPeriodicMpvMapES B (m + m)) c, Ψ⟫_ℂ =
        -⟪(blockPeriodicMpvMapES B (m + m)) c, Ψ⟫_ℂ := calc
      ⟪(blockPeriodicMpvMapES B (m + m)) c, Ψ⟫_ℂ
          = ⟪Matrix.toEuclideanLin T ((blockPeriodicMpvMapES B (m + m)) c), Ψ⟫_ℂ := by rw [hTv]
      _ = ⟪(blockPeriodicMpvMapES B (m + m)) c, Matrix.toEuclideanLin T Ψ⟫_ℂ := hT_selfAdj _ _
      _ = -⟪(blockPeriodicMpvMapES B (m + m)) c, Ψ⟫_ℂ := by rw [hT_Psi, inner_neg_right]
    exact CharZero.eq_neg_self_iff.mp hneg
  let H' := H - (E : ℂ) • 1
  have hH'form : ∀ u : EuclideanSpace ℂ (Cfg d (m + m)),
      (⟪u, Matrix.toEuclideanLin H' u⟫_ℂ).re =
        ∑ i, (hH.eigenvalues i - E) * ‖⟪hH.eigenvectorBasis i, u⟫_ℂ‖ ^ 2 := fun u ↦ by
    have hH'eig : ∀ i, Matrix.toEuclideanLin H' (hH.eigenvectorBasis i) =
        ((hH.eigenvalues i - E : ℝ) : ℂ) • hH.eigenvectorBasis i := fun i ↦ by
      have h1 : Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
          (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
        ext σ; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Complex.real_smul] using
          congrFun (hH.mulVec_eigenvectorBasis i) σ
      have h2 : Matrix.toEuclideanLin H' = Matrix.toEuclideanLin H - (E : ℂ) • LinearMap.id := by
        refine (LinearMap.map_sub (Matrix.toEuclideanLin (𝕜 := ℂ)).toLinearMap H _).trans
          (congrArg _ ((LinearMap.map_smul (Matrix.toEuclideanLin (𝕜 := ℂ)).toLinearMap _ _).trans
            (congrArg _ ?_)))
        exact Matrix.toLpLin_one 2
      rw [h2, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h1,
        Complex.ofReal_sub, sub_smul]
    have hrep := hH.eigenvectorBasis.sum_repr' u
    have hH'u : Matrix.toEuclideanLin H' u =
        ∑ i, (((hH.eigenvalues i - E : ℝ) : ℂ) * ⟪hH.eigenvectorBasis i, u⟫_ℂ) •
          hH.eigenvectorBasis i := by
      conv_lhs => rw [← hrep]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hH'eig i, smul_smul, mul_comm]
    have hinner : ⟪u, Matrix.toEuclideanLin H' u⟫_ℂ =
        ⟪∑ i, ⟪hH.eigenvectorBasis i, u⟫_ℂ • hH.eigenvectorBasis i,
          ∑ i, (((hH.eigenvalues i - E : ℝ) : ℂ) * ⟪hH.eigenvectorBasis i, u⟫_ℂ) •
            hH.eigenvectorBasis i⟫_ℂ := by rw [hrep, hH'u]
    rw [hinner, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  have hgapEig := ((isGapped_iff_eigenvalues hH).mp hGap).2
  have hPsi_gap : Δ * ‖Ψ‖ ^ 2 ≤ (⟪Ψ, Matrix.toEuclideanLin H' Ψ⟫_ℂ).re := by
    have hnorm : ‖Ψ‖ ^ 2 = ∑ i, ‖⟪hH.eigenvectorBasis i, Ψ⟫_ℂ‖ ^ 2 := by
      rw [← hH.eigenvectorBasis.repr.norm_map Ψ, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖hH.eigenvectorBasis.repr Ψ i‖ ^ 2 = _; rw [OrthonormalBasis.repr_apply_apply]
    rw [hH'form Ψ, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases hgapEig i with hi | hi
    · simp [hOrth _ (eigenvectorBasis_mem_groundSpace hH hi)]
    · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hPlus_nonneg : 0 ≤ (⟪Φ + Matrix.toEuclideanLin T Φ,
      Matrix.toEuclideanLin H' (Φ + Matrix.toEuclideanLin T Φ)⟫_ℂ).re := by
    rw [hH'form]; refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
    rcases hgapEig i with hi | hi <;> linarith
  have hTH' : T * H' * T = H' := by
    have h1 := sitePermOp_halfRotate_comm_hamiltonian (d := d) (m := m) h
    dsimp only at h1; rw [hTH] at h1
    change T * (H - (E : ℂ) • 1) * T = H - (E : ℂ) • 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [show T * H * T = H from h1, show T * T = 1 from hTsq]
  have hSym : (⟪Matrix.toEuclideanLin T Φ,
      Matrix.toEuclideanLin H' (Matrix.toEuclideanLin T Φ)⟫_ℂ).re =
      (⟪Φ, Matrix.toEuclideanLin H' Φ⟫_ℂ).re := by
    rw [hT_selfAdj]; congr 2
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
      ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hTH']
  have hPara : (⟪Ψ, Matrix.toEuclideanLin H' Ψ⟫_ℂ).re +
      (⟪Φ + Matrix.toEuclideanLin T Φ,
        Matrix.toEuclideanLin H' (Φ + Matrix.toEuclideanLin T Φ)⟫_ℂ).re =
      4 * (⟪Φ, Matrix.toEuclideanLin H' Φ⟫_ℂ).re := by
    simp only [Ψ, map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, Complex.sub_re, Complex.add_re, hSym]; ring
  linarith

/-! ### Exact bond-energy formulas and half-ring symmetry -/

private theorem inner_placeAlong_of_equiv {d N : ℕ} {P : Type*} [Fintype P]
    {w : Fin 2 ↪ Fin N} (h : MPOTensor.ChainOperator d 2)
    (e : (Fin N → Fin d) ≃ (Fin 2 → Fin d) × P)
    (he₁ : ∀ σ u, (e σ).1 u = σ (w u))
    (he_out : ∀ a b p q,
      (∀ v, (∀ u, w u ≠ v) → e.symm (a, p) v = e.symm (b, q) v) ↔ p = q)
    (Φ : EuclideanSpace ℂ (Fin N → Fin d)) :
    ⟪Φ, Matrix.toEuclideanLin (placeAlong w h) Φ⟫_ℂ =
      ∑ a : Fin 2 → Fin d, ∑ b : Fin 2 → Fin d, h a b *
        ∑ p : P, star (Φ (e.symm (a, p))) * Φ (e.symm (b, p)) := by
  classical
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.inner_apply, ← Complex.star_def, Finset.sum_mul]
  refine (Fintype.sum_equiv e _ (fun q ↦ ∑ r,
      placeAlong w h (e.symm q) (e.symm r) * Φ (e.symm r) * star (Φ (e.symm q)))
    (fun σ ↦ Fintype.sum_equiv e _ _ fun τ ↦ by simp [e.symm_apply_apply])).trans ?_
  simp only [Fintype.sum_prod_type]
  have hPA : ∀ a b p q, placeAlong w h (e.symm (a, p)) (e.symm (b, q)) =
      if p = q then h a b else 0 := fun a b p q ↦ by
    rw [placeAlong_apply]
    have hwin : ∀ x y, (fun u ↦ e.symm (x, y) (w u)) = x := fun x y ↦ funext fun u ↦ by
      rw [← he₁ (e.symm (x, y)) u, e.apply_symm_apply]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte]; split_ifs with h0
      · rw [hwin, hwin]
      · exact (h0 ((he_out a b p p).mpr rfl)).elim
    · simp only [mt (he_out a b p q).mp hpq, hpq, ↓reduceIte]
  simp only [hPA, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Transfer-matrix trace formula for the domain-wall bond at the cut `j = m - 1`. -/
theorem inner_domainWallState_term_cut {d k₁ k₂ : ℕ}
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (h : MPOTensor.ChainOperator d 2) {m : ℕ} (hm : 2 ≤ m) :
    haveI : NeZero (m + m) := ⟨by omega⟩
    ⟪domainWallState A₁ A₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) h).term ⟨m - 1, by omega⟩)
        (domainWallState A₁ A₂ X Y m)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin k₁) (Fin k₁) ℂ)
        ((Kraus.mapLM A₁ ^ (m - 1)).comp ((bondTransfer A₁ A₂ X h).comp
          ((Kraus.mapLM A₂ ^ (m - 1)).comp (conjLM Y Y)))) := by
  have : NeZero (m + m) := ⟨by omega⟩
  have h2 : 2 ≤ m + m := by omega
  rw [Interaction.translationInvariant_term_of_le h h2]
  let w := ringWindow h2 ⟨m - 1, by omega⟩
  have hw0 : w 0 = ⟨m - 1, by omega⟩ := Fin.ext (by
    simp only [w, ringWindow_apply, Fin.val_add, Fin.val_castLE, Fin.val_zero, add_zero]
    exact Nat.mod_eq_of_lt (by omega))
  have hw1 : w 1 = ⟨m, by omega⟩ := Fin.ext (by
    simp only [w, ringWindow_apply, Fin.val_add, Fin.val_castLE, Fin.val_one]
    rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let glue : (Fin 2 → Fin d) → (Fin (m - 1) → Fin d) × (Fin (m - 1) → Fin d) →
      (Fin (m + m) → Fin d) := fun a p i ↦
    if h1 : i.val < m - 1 then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = m - 1 then a 0
    else if h3 : i.val = m then a 1
    else p.2 ⟨i.val - (m + 1), by omega⟩
  let e : (Fin (m + m) → Fin d) ≃ (Fin 2 → Fin d) ×
      ((Fin (m - 1) → Fin d) × (Fin (m - 1) → Fin d)) :=
    { toFun := fun σ ↦ (fun j ↦ σ (w j),
        (fun i ↦ σ ⟨i.val, by omega⟩, fun i ↦ σ ⟨m + 1 + i.val, by omega⟩))
      invFun := fun q ↦ glue q.1 q.2
      left_inv := fun σ ↦ funext fun i ↦ by
        dsimp only [glue]; split_ifs with h1 h2 h3
        · rfl
        · rw [hw0]; congr 1; exact Fin.ext h2.symm
        · rw [hw1]; congr 1; exact Fin.ext h3.symm
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, u, v⟩ ↦ by
        ext j
        · fin_cases j <;> simp [glue, hw0, hw1, show ¬ (m < m - 1) by omega,
            show m ≠ m - 1 by omega]
        · simp [glue, j.isLt]
        · simp only [glue, show ¬ (m + 1 + j.val < m - 1) by omega,
            show ¬ (m + 1 + j.val = m - 1) by omega, show ¬ (m + 1 + j.val = m) by omega,
            ↓reduceDIte, show m + 1 + j.val - (m + 1) = j.val by omega, Fin.eta] }
  rw [inner_placeAlong_of_equiv h e (fun _ _ ↦ rfl) (fun a b p q ↦ ⟨fun hall ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simpa [e, glue, i.isLt] using hall ⟨i.val, by omega⟩ fun u hu ↦ by
        fin_cases u <;> simp [hw0, hw1, Fin.ext_iff] at hu <;> omega
    · simpa [e, glue, show ¬ (m + 1 + i.val < m - 1) by omega,
        show ¬ (m + 1 + i.val = m - 1) by omega, show ¬ (m + 1 + i.val = m) by omega] using
        hall ⟨m + 1 + i.val, by omega⟩ fun u hu ↦ by
          fin_cases u <;> simp [hw0, hw1, Fin.ext_iff] at hu <;> omega,
    by rintro rfl v hv; dsimp only [e, Equiv.coe_fn_symm_mk, glue]
       have hne0 : v.val ≠ m - 1 := fun heq ↦ hv 0 (hw0.trans (Fin.ext heq.symm))
       have hne1 : v.val ≠ m := fun heq ↦ hv 1 (hw1.trans (Fin.ext heq.symm))
       split_ifs <;> rfl⟩)]
  have heval : ∀ (a : Fin 2 → Fin d) (u v : Fin (m - 1) → Fin d),
      domainWallState A₁ A₂ X Y m (e.symm (a, (u, v))) =
        Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (a 0) * X * A₂ (a 1)) *
          Kraus.evalWord A₂ (List.ofFn v) * Y) := fun a u v ↦ by
    have hL : List.ofFn (fun i : Fin m ↦ glue a (u, v) ⟨i.val, by omega⟩) =
        List.ofFn u ++ [a 0] := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
      by_cases h1 : i < m - 1
      · simp [h1, glue]
      · simp [show i = m - 1 by omega, glue]
    have hR : List.ofFn (fun i : Fin m ↦ glue a (u, v) ⟨m + i.val, by omega⟩) =
        a 1 :: List.ofFn v := by
      apply List.ext_getElem (by simp; omega); intro i hi _
      simp only [List.length_ofFn] at hi
      cases i with
      | zero => simp [glue, show ¬ (m < m - 1) by omega, show m ≠ m - 1 by omega]
      | succ i =>
        simp only [List.getElem_ofFn, List.getElem_cons_succ, glue,
          show ¬ (m + (i + 1) < m - 1) by omega, show ¬ (m + (i + 1) = m - 1) by omega,
          show ¬ (m + (i + 1) = m) by omega, ↓reduceDIte, show m + (i + 1) - (m + 1) = i by omega]
    change Matrix.trace (Kraus.evalWord A₁ (List.ofFn (fun i : Fin m ↦
        glue a (u, v) ⟨i.val, by omega⟩)) * X *
      Kraus.evalWord A₂ (List.ofFn (fun i : Fin m ↦
        glue a (u, v) ⟨m + i.val, by omega⟩)) * Y) = _
    rw [hL, hR, Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
      Kraus.evalWord_cons, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [Fintype.sum_prod_type, heval]
  have htr : ∀ (a b : Fin 2 → Fin d) (u v : Fin (m - 1) → Fin d),
      star (Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (a 0) * X * A₂ (a 1)) *
          Kraus.evalWord A₂ (List.ofFn v) * Y)) *
        Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (b 0) * X * A₂ (b 1)) *
          Kraus.evalWord A₂ (List.ofFn v) * Y) =
      LinearMap.trace ℂ (Matrix (Fin k₁) (Fin k₁) ℂ)
        ((conjLM (Kraus.evalWord A₁ (List.ofFn u)) (Kraus.evalWord A₁ (List.ofFn u))).comp
          ((conjLM (A₁ (b 0) * X * A₂ (b 1)) (A₁ (a 0) * X * A₂ (a 1))).comp
            ((conjLM (Kraus.evalWord A₂ (List.ofFn v)) (Kraus.evalWord A₂ (List.ofFn v))).comp
              (conjLM Y Y)))) := fun _ _ _ _ ↦ by
    rw [← trace_conjLM, conjLM_comp, conjLM_comp, conjLM_comp]; simp only [Matrix.mul_assoc]
  simp_rw [htr, ← map_sum, ← comp_finsetSum, ← finsetSum_comp, sum_conjLM_evalWord,
    Kraus.mixedMapLM_self]
  simp only [bondTransfer, comp_finsetSum, finsetSum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, map_sum, map_smul, smul_eq_mul]

/-- Transfer-matrix trace formula for any bulk bond `j + 1 < m` inside the first half-ring. -/
theorem inner_domainWallState_term_bulk {d k₁ k₂ : ℕ}
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (h : MPOTensor.ChainOperator d 2) {m j : ℕ} (hj : j + 1 < m) :
    haveI : NeZero (m + m) := ⟨by omega⟩
    ⟪domainWallState A₁ A₂ X Y m, Matrix.toEuclideanLin
        ((Interaction.translationInvariant (m + m) h).term ⟨j, by omega⟩)
        (domainWallState A₁ A₂ X Y m)⟫_ℂ =
      LinearMap.trace ℂ (Matrix (Fin k₁) (Fin k₁) ℂ)
        ((Kraus.mapLM A₁ ^ j).comp ((bondTransfer A₁ A₁ 1 h).comp
          ((Kraus.mapLM A₁ ^ (m - 2 - j)).comp ((conjLM X X).comp
            ((Kraus.mapLM A₂ ^ m).comp (conjLM Y Y)))))) := by
  have : NeZero (m + m) := ⟨by omega⟩
  have h2 : 2 ≤ m + m := by omega
  rw [Interaction.translationInvariant_term_of_le h h2]
  let w := ringWindow h2 ⟨j, by omega⟩
  have hw0 : w 0 = ⟨j, by omega⟩ := Fin.ext (by
    simp only [w, ringWindow_apply, Fin.val_add, Fin.val_castLE, Fin.val_zero, add_zero]
    exact Nat.mod_eq_of_lt (by omega))
  have hw1 : w 1 = ⟨j + 1, by omega⟩ := Fin.ext (by
    simp only [w, ringWindow_apply, Fin.val_add, Fin.val_castLE, Fin.val_one]
    rw [Nat.mod_eq_of_lt (by omega)])
  let glue : (Fin 2 → Fin d) →
      (Fin j → Fin d) × (Fin (m - 2 - j) → Fin d) × (Fin m → Fin d) →
      (Fin (m + m) → Fin d) := fun a p i ↦
    if h1 : i.val < j then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = j then a 0
    else if h3 : i.val = j + 1 then a 1
    else if h4 : i.val < m then p.2.1 ⟨i.val - (j + 2), by omega⟩
    else p.2.2 ⟨i.val - m, by omega⟩
  let e : (Fin (m + m) → Fin d) ≃ (Fin 2 → Fin d) ×
      ((Fin j → Fin d) × (Fin (m - 2 - j) → Fin d) × (Fin m → Fin d)) :=
    { toFun := fun σ ↦ (fun k ↦ σ (w k),
        (fun i ↦ σ ⟨i.val, by omega⟩, fun i ↦ σ ⟨j + 2 + i.val, by omega⟩,
          fun i ↦ σ ⟨m + i.val, by omega⟩))
      invFun := fun q ↦ glue q.1 q.2
      left_inv := fun σ ↦ funext fun i ↦ by
        dsimp only [glue]; split_ifs with h1 h2 h3 h4
        · rfl
        · rw [hw0]; congr 1; exact Fin.ext h2.symm
        · rw [hw1]; congr 1; exact Fin.ext h3.symm
        · congr 1; exact Fin.ext (by dsimp only; omega)
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨a, u, r, v⟩ ↦ by
        ext k
        · fin_cases k <;> simp [glue, hw0, hw1, show ¬ (j + 1 < j) by omega]
        · simp [glue, k.isLt]
        · simp only [glue, show ¬ (j + 2 + k.val < j) by omega,
            show ¬ (j + 2 + k.val = j) by omega, show ¬ (j + 2 + k.val = j + 1) by omega,
            show j + 2 + k.val < m by omega, ↓reduceDIte,
            show j + 2 + k.val - (j + 2) = k.val by omega, Fin.eta]
        · simp only [glue, show ¬ (m + k.val < j) by omega, show ¬ (m + k.val = j) by omega,
            show ¬ (m + k.val = j + 1) by omega, show ¬ (m + k.val < m) by omega, ↓reduceDIte,
            show m + k.val - m = k.val by omega, Fin.eta] }
  rw [inner_placeAlong_of_equiv h e (fun _ _ ↦ rfl) (fun a b p q ↦ ⟨fun hall ↦ by
    rcases p with ⟨u₁, r₁, v₁⟩; rcases q with ⟨u₂, r₂, v₂⟩
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · simpa [e, glue, i.isLt] using hall ⟨i.val, by omega⟩ fun k hk ↦ by
        fin_cases k <;> simp [hw0, hw1, Fin.ext_iff] at hk <;> omega
    · simpa [e, glue, show ¬ (j + 2 + i.val < j) by omega, show ¬ (j + 2 + i.val = j) by omega,
        show ¬ (j + 2 + i.val = j + 1) by omega, show j + 2 + i.val < m by omega] using
        hall ⟨j + 2 + i.val, by omega⟩ fun k hk ↦ by
          fin_cases k <;> simp [hw0, hw1, Fin.ext_iff] at hk <;> omega
    · simpa [e, glue, show ¬ (m + i.val < j) by omega, show ¬ (m + i.val = j) by omega,
        show ¬ (m + i.val = j + 1) by omega, show ¬ (m + i.val < m) by omega] using
        hall ⟨m + i.val, by omega⟩ fun k hk ↦ by
          fin_cases k <;> simp [hw0, hw1, Fin.ext_iff] at hk <;> omega,
    by rintro rfl v hv; dsimp only [e, Equiv.coe_fn_symm_mk, glue]
       have hne0 : v.val ≠ j := fun heq ↦ hv 0 (hw0.trans (Fin.ext heq.symm))
       have hne1 : v.val ≠ j + 1 := fun heq ↦ hv 1 (hw1.trans (Fin.ext heq.symm))
       split_ifs <;> rfl⟩)]
  have heval : ∀ (a : Fin 2 → Fin d) (u : Fin j → Fin d) (r : Fin (m - 2 - j) → Fin d)
      (v : Fin m → Fin d),
      domainWallState A₁ A₂ X Y m (e.symm (a, (u, r, v))) =
        Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (a 0) * 1 * A₁ (a 1)) *
          Kraus.evalWord A₁ (List.ofFn r) * X * Kraus.evalWord A₂ (List.ofFn v) * Y) :=
    fun a u r v ↦ by
      have hL : List.ofFn (fun i : Fin m ↦ glue a (u, r, v) ⟨i.val, by omega⟩) =
          List.ofFn u ++ [a 0, a 1] ++ List.ofFn r := by
        apply List.ext_getElem (by simp; omega); intro i hi _
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
          List.length_cons, List.length_nil, glue]
        by_cases h1 : i < j
        · simp [h1, show i < j + 2 by omega]
        · by_cases h2 : i = j
          · subst h2; simp [show i < i + 2 by omega]
          · by_cases h3 : i = j + 1
            · subst h3; simp [h1, show j + 1 < j + 2 by omega, show j + 1 - j = 1 by omega]
            · simp [h1, h2, h3, show ¬ (i < j + 2) by omega, show i < m by omega]
      have hR : (fun i : Fin m ↦ glue a (u, r, v) ⟨m + i.val, by omega⟩) = v := funext fun i ↦ by
        simp only [glue, show ¬ (m + i.val < j) by omega, show ¬ (m + i.val = j) by omega,
          show ¬ (m + i.val = j + 1) by omega, show ¬ (m + i.val < m) by omega, ↓reduceDIte,
          show m + i.val - m = i.val by omega, Fin.eta]
      change Matrix.trace (Kraus.evalWord A₁ (List.ofFn (fun i : Fin m ↦
          glue a (u, r, v) ⟨i.val, by omega⟩)) * X *
        Kraus.evalWord A₂ (List.ofFn (fun i : Fin m ↦
          glue a (u, r, v) ⟨m + i.val, by omega⟩)) * Y) = _
      rw [hL, hR, Kraus.evalWord_append, Kraus.evalWord_append, Kraus.evalWord_cons,
        Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_one]
  simp only [Fintype.sum_prod_type, heval]
  have htr : ∀ (a b : Fin 2 → Fin d) (u : Fin j → Fin d) (r : Fin (m - 2 - j) → Fin d)
      (v : Fin m → Fin d),
      star (Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (a 0) * 1 * A₁ (a 1)) *
          Kraus.evalWord A₁ (List.ofFn r) * X * Kraus.evalWord A₂ (List.ofFn v) * Y)) *
        Matrix.trace (Kraus.evalWord A₁ (List.ofFn u) * (A₁ (b 0) * 1 * A₁ (b 1)) *
          Kraus.evalWord A₁ (List.ofFn r) * X * Kraus.evalWord A₂ (List.ofFn v) * Y) =
      LinearMap.trace ℂ (Matrix (Fin k₁) (Fin k₁) ℂ)
        ((conjLM (Kraus.evalWord A₁ (List.ofFn u)) (Kraus.evalWord A₁ (List.ofFn u))).comp
          ((conjLM (A₁ (b 0) * 1 * A₁ (b 1)) (A₁ (a 0) * 1 * A₁ (a 1))).comp
            ((conjLM (Kraus.evalWord A₁ (List.ofFn r)) (Kraus.evalWord A₁ (List.ofFn r))).comp
              ((conjLM X X).comp
                ((conjLM (Kraus.evalWord A₂ (List.ofFn v)) (Kraus.evalWord A₂ (List.ofFn v))).comp
                  (conjLM Y Y)))))) := fun _ _ _ _ _ ↦ by
    rw [← trace_conjLM, conjLM_comp, conjLM_comp, conjLM_comp, conjLM_comp, conjLM_comp]
    simp only [Matrix.mul_assoc]
  simp_rw [htr, ← map_sum, ← comp_finsetSum, ← finsetSum_comp, sum_conjLM_evalWord,
    Kraus.mixedMapLM_self]
  simp only [bondTransfer, comp_finsetSum, finsetSum_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, map_sum, map_smul, smul_eq_mul]

/-- Half-ring symmetry splits the total Hamiltonian expectation value of `domainWallState` into
the sum of the two swapped half-ring energies. -/
theorem inner_domainWallState_hamiltonian_eq_add {d k₁ k₂ : ℕ}
    (A₁ : MPSTensor d k₁) (A₂ : MPSTensor d k₂)
    (X : Matrix (Fin k₁) (Fin k₂) ℂ) (Y : Matrix (Fin k₂) (Fin k₁) ℂ)
    (h : MPOTensor.ChainOperator d 2) {m : ℕ} [NeZero (m + m)] :
    ⟪domainWallState A₁ A₂ X Y m,
        Matrix.toEuclideanLin (Interaction.translationInvariant (m + m) h).hamiltonian
          (domainWallState A₁ A₂ X Y m)⟫_ℂ =
      halfRingEnergy A₁ A₂ X Y h m + halfRingEnergy A₂ A₁ Y X h m := by
  let Φ := domainWallState A₁ A₂ X Y m
  let T := sitePermOp (α := Fin d) ((finRotate (m + m)) ^ m)
  obtain ⟨_, hTH⟩ := sitePermOp_halfRotate_invol d m
  have hshift : ∀ (r : ℕ) (i : Fin (m + m)),
      (Interaction.translationInvariant (m + m) h).term (i + Fin.ofNat (m + m) r) =
        sitePermOp ((finRotate (m + m)) ^ r) *
          (Interaction.translationInvariant (m + m) h).term i *
          (sitePermOp ((finRotate (m + m)) ^ r))ᴴ := fun r i ↦ by
    induction r with
    | zero => simp [sitePermOp_one]
    | succ r ih =>
      have hstep : i + Fin.ofNat (m + m) (r + 1) = (i + Fin.ofNat (m + m) r) + 1 := by
        rw [add_assoc]; congr 1; apply Fin.ext; simp [Fin.val_add, Nat.add_mod]
      rw [hstep, Interaction.translationInvariant_term_add_one, ih, pow_succ', ← sitePermOp_mul,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  have hhalf : ∀ j : Fin m,
      ⟪Φ, Matrix.toEuclideanLin
          ((Interaction.translationInvariant (m + m) h).term ⟨m + j.val, by omega⟩) Φ⟫_ℂ =
        ⟪domainWallState A₂ A₁ Y X m, Matrix.toEuclideanLin
          ((Interaction.translationInvariant (m + m) h).term ⟨j.val, by omega⟩)
          (domainWallState A₂ A₁ Y X m)⟫_ℂ := fun j ↦ by
    have hidx : (⟨m + j.val, by omega⟩ : Fin (m + m)) =
        ⟨j.val, by omega⟩ + Fin.ofNat (m + m) m := Fin.ext <| by
      have hjm : j.val < m := j.isLt
      have hm1 : m % (m + m) = m := Nat.mod_eq_of_lt (by omega)
      have hm2 : (j.val + m) % (m + m) = j.val + m := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.val_add, Fin.val_ofNat, hm1, hm2]; omega
    rw [hidx, hshift m ⟨j.val, by omega⟩,
      ← sitePermOp_halfRotate_mulVec_domainWallState A₁ A₂ X Y m]
    have hT_adj : ∀ u v, ⟪Matrix.toEuclideanLin T u, v⟫_ℂ = ⟪u, Matrix.toEuclideanLin T v⟫_ℂ :=
      fun u v ↦ by have h := inner_toEuclideanLin_conjTranspose T u v; rwa [hTH] at h
    rw [hT_adj, ← LinearMap.comp_apply, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
      ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
    dsimp only [T, Φ]; rw [hTH]
  simp only [Interaction.hamiltonian, map_sum, LinearMap.sum_apply, inner_sum, halfRingEnergy]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _
    (fun i : Fin m ⊕ Fin m ↦ ⟪Φ, Matrix.toEuclideanLin
      ((Interaction.translationInvariant (m + m) h).term (finSumFinEquiv i)) Φ⟫_ℂ)
    (fun _ ↦ by dsimp only [Φ]; simp), Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ hhalf j)

end MPSTensor.MPOSymmetry
