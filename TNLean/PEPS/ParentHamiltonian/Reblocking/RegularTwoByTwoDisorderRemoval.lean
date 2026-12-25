/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoInhomogeneousUnitary
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoNonzero
import TNLean.PEPS.ParentHamiltonian.Torus.Labelled.TorusLabelledParentGroundSpace

/-!
# Depth-0 disorder removal and spectral helpers for `2 × 2` regular PEPS parents

We establish finite-dimensional spectral, characteristic-polynomial, and Loewner comparison
lemmas together with **exact depth-0 disorder removal** on literal fine `2 × 2` labelled
plaquette parents (`width, height ≥ 2`):

For any site-dependent (`disordered`) regular `G`-isometric PEPS `a` on `TorusVertex width height`
and any homogeneous fixed-point tensor `a₀`, a product of on-site unitaries `W_f = ⨂_v W_a(v)`
conjugates the heterogeneous canonical `2 × 2` plaquette parent Hamiltonian `H^{plaq}(a)`
term-by-term onto the homogeneous fixed-point Hamiltonian `H^{plaq}(a₀)`, yielding exact
`charpoly` and `spectrum ℂ` equality, positivity, frustration-freeness, and
`ker H^{plaq}(a) = G(a)`.

Source: SCP10, arXiv:1001.3807, Section 5 and Observation 6.6
(`Papers/1001.3807/paper_v3.tex`, lines 1440–1525, 1888–1915); see
`docs/paper-gaps/scp10_twisted_two_by_two_regular_fixed_point.tex`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

/-! ### Spectral, characteristic-polynomial, and Loewner comparison helpers -/

section SpectralAndLoewnerHelpers

/-- Unitary equivalence between finite index spaces preserves characteristic polynomials. -/
theorem charpoly_conj_of_isUnitaryBetween {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix β α ℂ} (hM : M.IsUnitaryBetween)
    (A : Matrix α α ℂ) : (M * A * Mᴴ).charpoly = A.charpoly := by
  let e : (α → ℂ) ≃ₗ[ℂ] (β → ℂ) :=
    { Matrix.mulVecLin M with
      invFun := Matrix.mulVecLin Mᴴ
      left_inv := fun v ↦ by
        change Mᴴ *ᵥ (M *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hM.1, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change M *ᵥ (Mᴴ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hM.2, Matrix.one_mulVec] }
  have hcard : Fintype.card α = Fintype.card β := by
    simpa [Module.finrank_pi] using e.finrank_eq
  have hcomm := Matrix.charpoly_mul_comm' (M * A) Mᴴ
  rw [hcard, ← Matrix.mul_assoc Mᴴ M A, hM.1, Matrix.one_mul] at hcomm
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hcomm

/-- Unitary equivalence between finite index spaces preserves the complex spectrum. -/
theorem spectrum_conj_of_isUnitaryBetween {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix β α ℂ} (hM : M.IsUnitaryBetween)
    (A : Matrix α α ℂ) : spectrum ℂ (M * A * Mᴴ) = spectrum ℂ A := by
  let φ : Matrix α α ℂ ≃ₐ[ℂ] Matrix β β ℂ :=
    { toFun := fun X ↦ M * X * Mᴴ
      invFun := fun Y ↦ Mᴴ * Y * M
      left_inv := fun X ↦ by
        calc Mᴴ * (M * X * Mᴴ) * M = (Mᴴ * M) * X * (Mᴴ * M) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hM.1, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        calc M * (Mᴴ * Y * M) * Mᴴ = (M * Mᴴ) * Y * (M * Mᴴ) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hM.2, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun X Y ↦ by
        calc M * (X * Y) * Mᴴ = M * X * (Mᴴ * M) * Y * Mᴴ := by
              rw [hM.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (M * X * Mᴴ) * (M * Y * Mᴴ) := by simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul] }
  exact AlgEquiv.spectrum_eq φ A

private theorem spectrum_diagonal_eq_range {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℂ) : spectrum ℂ (Matrix.diagonal f) = Set.range f := by
  ext z; simp only [spectrum.mem_iff, Set.mem_range, Algebra.algebraMap_eq_smul_one]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [sub_eq_zero, eq_comm]

private theorem isUnitaryBetween_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U.IsUnitaryBetween :=
  ⟨by change Uᴴ * U = 1
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU,
   by change U * Uᴴ = 1
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU⟩

/-- For Hermitian matrices `A, B`, the complex spectrum of `A ⊗ 1 + 1 ⊗ B` is the exact
Minkowski sum `{λ + μ | λ ∈ spectrum ℂ A, μ ∈ spectrum ℂ B}`. -/
theorem spectrum_kronecker_tensorSum_of_isHermitian {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum ℂ (Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B) =
      {z : ℂ | ∃ x ∈ spectrum ℂ A, ∃ y ∈ spectrum ℂ B, z = x + y} := by
  let UA : Matrix α α ℂ := hA.eigenvectorUnitary
  let UB : Matrix β β ℂ := hB.eigenvectorUnitary
  let U : Matrix (α × β) (α × β) ℂ := Matrix.kroneckerMap (· * ·) UA UB
  have hUA : UA.IsUnitaryBetween :=
    isUnitaryBetween_of_mem_unitaryGroup hA.eigenvectorUnitary.property
  have hUB : UB.IsUnitaryBetween :=
    isUnitaryBetween_of_mem_unitaryGroup hB.eigenvectorUnitary.property
  have hU : U.IsUnitaryBetween :=
    ⟨by change (Matrix.kroneckerMap (· * ·) UA UB)ᴴ * Matrix.kroneckerMap (· * ·) UA UB = 1
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.1, hUB.1,
          Matrix.one_kronecker_one],
     by change Matrix.kroneckerMap (· * ·) UA UB * (Matrix.kroneckerMap (· * ·) UA UB)ᴴ = 1
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUA.2, hUB.2,
          Matrix.one_kronecker_one]⟩
  have hAdiag : A = UA * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * UAᴴ := by
    simpa [UA, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hBdiag : B = UB * Matrix.diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * UBᴴ := by
    simpa [UB, Matrix.star_eq_conjTranspose, Function.comp_def] using hB.spectral_theorem
  have hconj : Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B =
      U * Matrix.diagonal (fun p : α × β ↦ (hA.eigenvalues p.1 : ℂ) + (hB.eigenvalues p.2 : ℂ)) *
        Uᴴ := by
    have h1 : Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ) =
        U * Matrix.kroneckerMap (· * ·)
          (Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)) 1 * Uᴴ := by
      calc Matrix.kroneckerMap (· * ·) A (1 : Matrix β β ℂ) =
            Matrix.kroneckerMap (· * ·)
              (UA * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * UAᴴ)
              (UB * 1 * UBᴴ) := by rw [← hAdiag, Matrix.mul_one, hUB.2]
        _ = U * Matrix.kroneckerMap (· * ·)
              (Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)) 1 * Uᴴ := by
              simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have h2 : Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B =
        U * Matrix.kroneckerMap (· * ·) 1
          (Matrix.diagonal fun j ↦ (hB.eigenvalues j : ℂ)) * Uᴴ := by
      calc Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) B =
            Matrix.kroneckerMap (· * ·) (UA * 1 * UAᴴ)
              (UB * Matrix.diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) * UBᴴ) := by
                rw [← hBdiag, Matrix.mul_one, hUA.2]
        _ = U * Matrix.kroneckerMap (· * ·) 1
              (Matrix.diagonal fun j ↦ (hB.eigenvalues j : ℂ)) * Uᴴ := by
              simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  rw [hconj, spectrum_conj_of_isUnitaryBetween hU, spectrum_diagonal_eq_range]
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, hA.spectrum_eq_image_range,
    hB.spectrum_eq_image_range, Set.mem_image, RCLike.ofReal_eq_complex_ofReal]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩; exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩; exact ⟨(i, j), rfl⟩

/-- Any two PSD matrices with the same kernel are comparable by positive scalar multiples. -/
theorem exists_pos_smul_le_of_posSemidef_of_ker_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : (Matrix.toEuclideanLin A).ker = (Matrix.toEuclideanLin B).ker) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ (κ : ℂ) • A ≤ B ∧ B ≤ (C : ℂ) • A := by
  have hproj_bounds : ∀ {X : Matrix α α ℂ} (hX : X.PosSemidef),
      ∃ (Q : Matrix α α ℂ) (m M : ℝ), IsStarProjection Q ∧
        (Matrix.toEuclideanLin Q).ker = (Matrix.toEuclideanLin X).ker ∧
        0 < m ∧ 0 < M ∧ (m : ℂ) • Q ≤ X ∧ X ≤ (M : ℂ) • Q := by
    intro X hX
    let U : Matrix α α ℂ := hX.isHermitian.eigenvectorUnitary
    let eig := hX.isHermitian.eigenvalues
    let Dsupp : Matrix α α ℂ := Matrix.diagonal fun i ↦ if eig i = 0 then (0 : ℂ) else 1
    let Q : Matrix α α ℂ := U * Dsupp * Uᴴ
    have hU : U.IsUnitaryBetween :=
      isUnitaryBetween_of_mem_unitaryGroup hX.isHermitian.eigenvectorUnitary.property
    have hXdiag : X = U * Matrix.diagonal (fun i ↦ (eig i : ℂ)) * Uᴴ := by
      simpa [U, eig, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hX.isHermitian.spectral_theorem
    have hQproj : IsStarProjection Q := by
      refine ⟨?_, ?_⟩
      · change U * Dsupp * Uᴴ * (U * Dsupp * Uᴴ) = U * Dsupp * Uᴴ
        calc U * Dsupp * Uᴴ * (U * Dsupp * Uᴴ) = U * (Dsupp * (Uᴴ * U) * Dsupp) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (Dsupp * Dsupp) * Uᴴ := by rw [hU.1, Matrix.mul_one]
          _ = U * Dsupp * Uᴴ := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
      · change (U * Dsupp * Uᴴ)ᴴ = U * Dsupp * Uᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
        congr 2; ext i j
        simp only [Matrix.conjTranspose_apply, Dsupp, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; split_ifs <;> simp
        · simp [h, Ne.symm h]
    have hQker : (Matrix.toEuclideanLin Q).ker = (Matrix.toEuclideanLin X).ker := by
      ext ψ; simp only [LinearMap.mem_ker]
      have hiff (f : α → ℂ) :
          Matrix.toEuclideanLin (U * Matrix.diagonal f * Uᴴ) ψ = 0 ↔
            ∀ i, f i * (Uᴴ *ᵥ ψ.ofLp) i = 0 := by
        constructor
        · intro h0 i
          have h1 := congrArg (Uᴴ *ᵥ ·) (congrArg WithLp.ofLp h0)
          change Uᴴ *ᵥ ((U * Matrix.diagonal f * Uᴴ) *ᵥ ψ.ofLp) = Uᴴ *ᵥ 0 at h1
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Uᴴ,
            ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
          simpa [Matrix.mulVec_diagonal] using congrFun h1 i
        · intro hf; apply WithLp.ofLp_injective 2
          change (U * Matrix.diagonal f * Uᴴ) *ᵥ ψ.ofLp = 0
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hd : Matrix.diagonal f *ᵥ (Uᴴ *ᵥ ψ.ofLp) = 0 :=
            funext fun i ↦ by rw [Matrix.mulVec_diagonal]; exact hf i
          rw [hd, Matrix.mulVec_zero]
      rw [hXdiag]; dsimp only [Q, Dsupp]; rw [hiff, hiff]
      refine forall_congr' fun i ↦ ?_
      by_cases h0 : eig i = 0
      · simp [h0]
      · simp [h0, Complex.ofReal_ne_zero.mpr h0]
    let S : Finset α := Finset.univ.filter fun i ↦ eig i ≠ 0
    have hconj_le (f g : α → ℝ) (hfg : ∀ i, f i ≤ g i) :
        U * Matrix.diagonal (fun i ↦ (f i : ℂ)) * Uᴴ ≤
          U * Matrix.diagonal (fun i ↦ (g i : ℂ)) * Uᴴ := by
      rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      have hpsd : (Matrix.diagonal fun i ↦ ((g i : ℂ) - (f i : ℂ))).PosSemidef := by
        have : (fun i ↦ (g i : ℂ) - (f i : ℂ)) = fun i ↦ ((g i - f i : ℝ) : ℂ) :=
          funext fun i ↦ (Complex.ofReal_sub _ _).symm
        rw [this]
        exact Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (sub_nonneg.mpr (hfg i))
      exact hpsd.mul_mul_conjTranspose_same U
    by_cases hS : S.Nonempty
    · let m := S.inf' hS eig; let M := S.sup' hS eig
      have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun i hi ↦
        lt_of_le_of_ne (hX.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)
      obtain ⟨i₀, hi₀⟩ := hS
      have hM : 0 < M :=
        lt_of_lt_of_le (lt_of_lt_of_le hm (Finset.inf'_le eig hi₀)) (Finset.le_sup' eig hi₀)
      refine ⟨Q, m, M, hQproj, hQker, hm, hM, ?_, ?_⟩
      · rw [hXdiag]; dsimp only [Q, Dsupp]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        have heq : ((m : ℂ) • fun i ↦ if eig i = 0 then (0 : ℂ) else 1) =
            fun i ↦ (((if eig i = 0 then 0 else m) : ℝ) : ℂ) :=
          funext fun i ↦ by by_cases h : eig i = 0 <;> simp [h]
        rw [heq]; refine hconj_le _ _ fun i ↦ ?_
        by_cases hi : eig i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          exact Finset.inf'_le eig (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · rw [hXdiag]; dsimp only [Q, Dsupp]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        have heq : ((M : ℂ) • fun i ↦ if eig i = 0 then (0 : ℂ) else 1) =
            fun i ↦ (((if eig i = 0 then 0 else M) : ℝ) : ℂ) :=
          funext fun i ↦ by by_cases h : eig i = 0 <;> simp [h]
        rw [heq]; refine hconj_le _ _ fun i ↦ ?_
        by_cases hi : eig i = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]
          exact Finset.le_sup' eig (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · have hall0 : ∀ i : α, eig i = 0 := fun i ↦ by
        by_contra hne; exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      have hX0 : X = 0 := by rw [hXdiag]; simp [hall0]
      have hQ0 : Q = 0 := by dsimp only [Q, Dsupp]; simp [hall0]
      refine ⟨Q, 1, 1, hQproj, hQker, one_pos, one_pos, by simp [hX0, hQ0], by simp [hX0, hQ0]⟩
  obtain ⟨QA, mA, MA, hQA, hkerA, hmA, hMA, hleA, hgeA⟩ := hproj_bounds hA
  obtain ⟨QB, mB, MB, hQB, hkerB, hmB, hMB, hleB, hgeB⟩ := hproj_bounds hB
  have hQeq : QA = QB := by
    have hkeq : (Matrix.toEuclideanLin QA).ker = (Matrix.toEuclideanLin QB).ker :=
      hkerA.trans (hker.trans hkerB.symm)
    have hmul (P R : Matrix α α ℂ) (hP : IsStarProjection P)
        (hk : (Matrix.toEuclideanLin P).ker ≤ (Matrix.toEuclideanLin R).ker) : R * P = R := by
      have h0 : R * (1 - P) = 0 := by
        ext i j
        have hv : WithLp.toLp 2 ((1 - P) *ᵥ Pi.single j 1) ∈ (Matrix.toEuclideanLin P).ker := by
          rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2
          change P *ᵥ ((1 - P) *ᵥ Pi.single j 1) = 0
          rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP.isIdempotentElem.eq,
            sub_self, Matrix.zero_mulVec]
        have hr : R *ᵥ ((1 - P) *ᵥ Pi.single j 1) = 0 := congrArg WithLp.ofLp (hk hv)
        rw [Matrix.mulVec_mulVec] at hr
        simpa [Matrix.mulVec_single_one] using congrFun hr i
      rw [Matrix.mul_sub, Matrix.mul_one] at h0; exact (sub_eq_zero.mp h0).symm
    have h1 := hmul QA QB hQA hkeq.le
    have h2 := hmul QB QA hQB hkeq.ge
    have h2' := congrArg Matrix.conjTranspose h2
    rw [Matrix.conjTranspose_mul, show QAᴴ = QA from hQA.isSelfAdjoint,
      show QBᴴ = QB from hQB.isSelfAdjoint] at h2'
    exact h2'.symm.trans h1
  subst hQeq
  refine ⟨mB / MA, MB / mA, div_pos hmB hMA, div_pos hMB hmA, ?_, ?_⟩
  · have h1 : ((mB / MA : ℝ) : ℂ) • A ≤ ((mB / MA : ℝ) : ℂ) • ((MA : ℂ) • QA) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hgeA).smul (Complex.zero_le_real.mpr (div_pos hmB hMA).le)
    rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hMA.ne'] at h1
    exact h1.trans hleB
  · have h1 : ((MB / mA : ℝ) : ℂ) • ((mA : ℂ) • QA) ≤ ((MB / mA : ℝ) : ℂ) • A := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hleA).smul (Complex.zero_le_real.mpr (div_pos hMB hmA).le)
    rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hmA.ne'] at h1
    exact hgeB.trans h1

/-- Uniform spectral-gap inheritance under tensor-sum Hamiltonians `H_c ⊗ 1 + 1 ⊗ H_anc` for all
real gap bounds `γ, δ : ℝ`. -/
theorem spectralGap_kronecker_tensorSum {C Anc : Type*} [Fintype C] [DecidableEq C]
    [Fintype Anc] [DecidableEq Anc] {Hc : Matrix C C ℂ} {Hanc : Matrix Anc Anc ℂ}
    {PcProj : Matrix C C ℂ} {Pω : Matrix Anc Anc ℂ}
    (hHc : Hc.PosSemidef) (hHanc : Hanc.PosSemidef)
    (hPcProj : IsStarProjection PcProj) (hPω : IsStarProjection Pω)
    {γ δ : ℝ} (hγ : (γ : ℂ) • (1 - PcProj) ≤ Hc) (hδ : (δ : ℂ) • (1 - Pω) ≤ Hanc) :
    ((min γ δ : ℝ) : ℂ) • (1 - Matrix.kroneckerMap (· * ·) PcProj Pω) ≤
      Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc := by
  let Qc := (1 : Matrix C C ℂ) - PcProj; let Qa := (1 : Matrix Anc Anc ℂ) - Pω
  have hQc : Qc.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hPcProj.one_sub.nonneg
  have hQa : Qa.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hPω.one_sub.nonneg
  have hPc_psd : PcProj.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hPcProj.nonneg
  have hid1 : (1 : Matrix (C × Anc) (C × Anc) ℂ) - Matrix.kroneckerMap (· * ·) PcProj Pω =
      Matrix.kroneckerMap (· * ·) Qc 1 + Matrix.kroneckerMap (· * ·) 1 Qa -
        Matrix.kroneckerMap (· * ·) Qc Qa := by
    ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
    simp only [Qc, Qa, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hc : c₁ = c₂ <;> by_cases hr : r₁ = r₂ <;> simp [hc, hr] <;> ring
  have h1sub_psd : ((1 : Matrix (C × Anc) (C × Anc) ℂ) -
      Matrix.kroneckerMap (· * ·) PcProj Pω).PosSemidef := by
    have hid2 : (1 : Matrix (C × Anc) (C × Anc) ℂ) - Matrix.kroneckerMap (· * ·) PcProj Pω =
        Matrix.kroneckerMap (· * ·) Qc 1 + Matrix.kroneckerMap (· * ·) PcProj Qa := by
      ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
      simp only [Qc, Qa, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hc : c₁ = c₂ <;> by_cases hr : r₁ = r₂ <;> simp [hc, hr] <;> ring
    rw [hid2]
    exact (hQc.kronecker Matrix.PosSemidef.one).add (hPc_psd.kronecker hQa)
  by_cases hm : 0 ≤ min γ δ
  · rw [Matrix.le_iff, hid1]
    have hsplit : Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc -
        ((min γ δ : ℝ) : ℂ) • (Matrix.kroneckerMap (· * ·) Qc 1 +
          Matrix.kroneckerMap (· * ·) 1 Qa - Matrix.kroneckerMap (· * ·) Qc Qa) =
        Matrix.kroneckerMap (· * ·) (Hc - ((min γ δ : ℝ) : ℂ) • Qc) 1 +
        Matrix.kroneckerMap (· * ·) 1 (Hanc - ((min γ δ : ℝ) : ℂ) • Qa) +
        ((min γ δ : ℝ) : ℂ) • Matrix.kroneckerMap (· * ·) Qc Qa := by
      ext ⟨c₁, r₁⟩ ⟨c₂, r₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    rw [hsplit]
    have hHc' : (Hc - ((min γ δ : ℝ) : ℂ) • Qc).PosSemidef := by
      have : Hc - ((min γ δ : ℝ) : ℂ) • Qc =
          (Hc - (γ : ℂ) • Qc) + (((γ - min γ δ : ℝ) : ℂ) • Qc) := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [this]
      exact (Matrix.le_iff.mp hγ).add
        (hQc.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (min_le_left γ δ))))
    have hHanc' : (Hanc - ((min γ δ : ℝ) : ℂ) • Qa).PosSemidef := by
      have : Hanc - ((min γ δ : ℝ) : ℂ) • Qa =
          (Hanc - (δ : ℂ) • Qa) + (((δ - min γ δ : ℝ) : ℂ) • Qa) := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [this]
      exact (Matrix.le_iff.mp hδ).add
        (hQa.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (min_le_right γ δ))))
    exact ((hHc'.kronecker Matrix.PosSemidef.one).add
      (Matrix.PosSemidef.one.kronecker hHanc')).add
      ((hQc.kronecker hQa).smul (Complex.zero_le_real.mpr hm))
  · push Not at hm
    rw [Matrix.le_iff]
    have hrew : Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc -
        ((min γ δ : ℝ) : ℂ) • (1 - Matrix.kroneckerMap (· * ·) PcProj Pω) =
        (Matrix.kroneckerMap (· * ·) Hc 1 + Matrix.kroneckerMap (· * ·) 1 Hanc) +
        ((-(min γ δ) : ℝ) : ℂ) • (1 - Matrix.kroneckerMap (· * ·) PcProj Pω) := by
      rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    rw [hrew]
    exact ((hHc.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.one.kronecker hHanc)).add
      (h1sub_psd.smul (Complex.zero_le_real.mpr (neg_nonneg.mpr hm.le)))

end SpectralAndLoewnerHelpers

/-! ### Exact depth-0 disorder removal on literal `2 × 2` plaquette parents -/

section DepthZeroDisorderRemoval

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

local notation "TV" => TorusVertex width height
local notation "PR" => torusLabelledPlaquetteRegion (width := width) (height := height)
local notation "RP" => RegionPhysicalConfig (d := d)
local notation "RegIso" => fun (t : (Fin 4 → G) → Fin d → ℂ) ↦
  IsGIsometric (regularLegRepresentation (G := G) (Fin 4)) (regularSiteMap t)

/-- Site-dependent open four-site `2 × 2` plaquette contraction on `TorusLabelledBond`.
Agrees definitionally with `torusLabelledPlaquetteOpenWeight` for homogeneous tensors.
Source: SCP10, Section 5 and Theorem 6.15. -/
def torusLabelledPlaquetteOpenWeightHet (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV)
    (θ : Fin 4 × Fin 2 → G) (σ : RP (PR q)) : ℂ :=
  ∑ x : Fin 4 → G, ∏ i : Fin 4,
    let c := plaquetteCornerTuple θ x i
    a (torusLabelledPlaquetteCorner q i).val ![c.1, c.2.1, c.2.2.1, c.2.2.2]
      (σ (torusLabelledPlaquetteCorner q i))

/-- Site-dependent local `2 × 2` plaquette ground space on `TorusLabelledBond`. SCP10, §5. -/
def torusLabelledPlaquetteGroundSpaceHet (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    Submodule ℂ (RP (PR q) → ℂ) :=
  Submodule.span ℂ (Set.range (torusLabelledPlaquetteOpenWeightHet a q))

/-- The ground space of a plaquette for inhomogeneous tensors, in the Euclidean space of
configurations. -/
def plaquetteGroundSpaceHetES (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    Submodule ℂ (EuclideanSpace ℂ (RP (PR q))) :=
  (torusLabelledPlaquetteGroundSpaceHet a q).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

/-- Site-dependent canonical `2 × 2` plaquette orthogonal projector onto
`(torusLabelledPlaquetteGroundSpaceHet a q)ᗮ`. Source: SCP10, Section 5. -/
def torusLabelledPlaquetteProjectorHet (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    Matrix (RP (PR q)) (RP (PR q)) ℂ :=
  (plaquetteGroundSpaceHetES a q)ᗮ.starProjectionMatrix

/-- Site-dependent canonical `2 × 2` plaquette-projector interaction on `TorusVertex`. SCP10, §5. -/
def torusLabelledPlaquetteInteractionHet (a : TV → (Fin 4 → G) → Fin d → ℂ) :
    ManyBody.Interaction (fun _ : TV ↦ Fin d) PR :=
  ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR (torusLabelledPlaquetteProjectorHet a)

/-- Site-dependent canonical `2 × 2` plaquette-projector Hamiltonian `H^{plaq}(a)`. SCP10, §5. -/
def torusLabelledPlaquetteHamiltonianHet (a : TV → (Fin 4 → G) → Fin d → ℂ) :
    Matrix (TV → Fin d) (TV → Fin d) ℂ :=
  (torusLabelledPlaquetteInteractionHet a).hamiltonian

omit [Group G] [DecidableEq G] in
private theorem torusLabelledPlaquetteProjectorHet_posSemidef
    (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    (torusLabelledPlaquetteProjectorHet a q).PosSemidef := by
  have hp := (plaquetteGroundSpaceHetES a q)ᗮ.isStarProjection_starProjectionMatrix
  have hmul : torusLabelledPlaquetteProjectorHet a q =
      (torusLabelledPlaquetteProjectorHet a q)ᴴ * torusLabelledPlaquetteProjectorHet a q := by
    rw [show (torusLabelledPlaquetteProjectorHet a q)ᴴ =
        torusLabelledPlaquetteProjectorHet a q from hp.isSelfAdjoint]
    exact hp.isIdempotentElem.symm
  rw [hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _

omit [Group G] [DecidableEq G] in
private theorem torusLabelledPlaquetteInteractionHet_term
    (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    (torusLabelledPlaquetteInteractionHet a).term q =
      ManyBody.place (X := fun _ : TV ↦ Fin d) (PR q) (torusLabelledPlaquetteProjectorHet a q) :=
  rfl

omit [Group G] [DecidableEq G] in
private theorem torusLabelledPlaquetteInteractionHet_term_posSemidef
    (a : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
    ((torusLabelledPlaquetteInteractionHet a).term q).PosSemidef := by
  rw [torusLabelledPlaquetteInteractionHet_term]
  exact ManyBody.posSemidef_place (torusLabelledPlaquetteProjectorHet_posSemidef a q)

omit [Group G] [DecidableEq G] in
/-- One local conjugation of the canonical plaquette projector by the product of the on-site
unitaries that carry the site Gram data onto the homogeneous Gram data. SCP10, §5. -/
private theorem piKronecker_mul_torusLabelledPlaquetteProjectorHet_mul_conjTranspose
    {a : TV → (Fin 4 → G) → Fin d → ℂ} {a₀ : (Fin 4 → G) → Fin d → ℂ}
    {c : TV → ℝ} (hc : ∀ v, 0 < c v) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (Wa : TV → Matrix.unitaryGroup (Fin d) ℂ)
    (hWa : ∀ v (s : Fin d) (η : Fin 4 → G),
      (∑ t : Fin d, (Wa v : Matrix (Fin d) (Fin d) ℂ) s t * a v η t) =
        (Real.sqrt (c v / c₀) : ℂ) * a₀ η s)
    (q : TV) :
    let Wq : Matrix (RP (PR q)) (RP (PR q)) ℂ :=
      Matrix.piKronecker fun v : PR q ↦ (Wa v.val : Matrix (Fin d) (Fin d) ℂ)
    Wq * torusLabelledPlaquetteProjectorHet a q * Wqᴴ =
      torusLabelledPlaquetteProjector (fun t r d' l ↦ a₀ ![t, r, d', l]) q := by
  intro Wq
  have hWq_ub : Wq.IsUnitaryBetween :=
    isUnitaryBetween_of_mem_unitaryGroup
      (Matrix.piKronecker_mem_unitaryGroup fun v : PR q ↦ (Wa v.val).property)
  let Uq : EuclideanSpace ℂ (RP (PR q)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (RP (PR q)) :=
    { toLinearEquiv :=
        { Matrix.toEuclideanLin Wq with
          invFun := Matrix.toEuclideanLin Wqᴴ
          left_inv := fun ψ ↦ by
            change (Matrix.toEuclideanLin Wqᴴ ∘ₗ Matrix.toEuclideanLin Wq) ψ = ψ
            rw [← Matrix.toLpLin_mul_same, hWq_ub.1, Matrix.toLpLin_one, LinearMap.id_apply]
          right_inv := fun ψ ↦ by
            change (Matrix.toEuclideanLin Wq ∘ₗ Matrix.toEuclideanLin Wqᴴ) ψ = ψ
            rw [← Matrix.toLpLin_mul_same, hWq_ub.2, Matrix.toLpLin_one, LinearMap.id_apply] }
      norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖Matrix.toEuclideanLin Wq ψ‖ ^ 2 = ‖ψ‖ ^ 2
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          show (Matrix.toEuclideanLin Wqᴴ) (Matrix.toEuclideanLin Wq ψ) = ψ by
            change (Matrix.toEuclideanLin Wqᴴ ∘ₗ Matrix.toEuclideanLin Wq) ψ = ψ
            rw [← Matrix.toLpLin_mul_same, hWq_ub.1, Matrix.toLpLin_one, LinearMap.id_apply]] }
  let r : ℝ := ∏ i : Fin 4, Real.sqrt (c (torusLabelledPlaquetteCorner q i).val / c₀)
  have hr_pos : 0 < r := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (div_pos (hc _) hc₀)
  have hweight (θ : Fin 4 × Fin 2 → G) :
      Wq *ᵥ torusLabelledPlaquetteOpenWeightHet a q θ =
        (r : ℂ) • torusLabelledPlaquetteOpenWeightHet (fun _ ↦ a₀) q θ := by
    funext σ
    simp only [Matrix.mulVec, dotProduct, Wq, Matrix.piKronecker_apply,
      torusLabelledPlaquetteOpenWeightHet, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, r,
      Complex.ofReal_prod]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    let eC : (Fin 4 → Fin d) ≃ RP (PR q) :=
      Equiv.piCongrLeft' (fun _ ↦ Fin d) (torusLabelledPlaquetteCorner q)
    rw [← eC.sum_comp]
    let f (i : Fin 4) (t : Fin d) : ℂ :=
      (Wa (torusLabelledPlaquetteCorner q i).val : Matrix (Fin d) (Fin d) ℂ)
        (σ (torusLabelledPlaquetteCorner q i)) t *
      a (torusLabelledPlaquetteCorner q i).val
        ![(plaquetteCornerTuple θ x i).1, (plaquetteCornerTuple θ x i).2.1,
          (plaquetteCornerTuple θ x i).2.2.1, (plaquetteCornerTuple θ x i).2.2.2] t
    have hfac (s : Fin 4 → Fin d) :
        (∏ v : PR q, (Wa v.val : Matrix (Fin d) (Fin d) ℂ) (σ v) (eC s v)) *
          (∏ i : Fin 4, let cp := plaquetteCornerTuple θ x i
            a (torusLabelledPlaquetteCorner q i).val ![cp.1, cp.2.1, cp.2.2.1, cp.2.2.2]
              (eC s (torusLabelledPlaquetteCorner q i))) =
        ∏ i : Fin 4, f i (s i) := by
      rw [← (torusLabelledPlaquetteCorner q).prod_comp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have he : eC s (torusLabelledPlaquetteCorner q i) = s i := by
        simp [eC, Equiv.piCongrLeft'_apply]
      rw [he]
    rw [Finset.sum_congr rfl fun s _ ↦ hfac s, ← Fintype.prod_sum f, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact hWa (torusLabelledPlaquetteCorner q i).val (σ (torusLabelledPlaquetteCorner q i)) _
  have hsub : Submodule.map Uq.toLinearMap (plaquetteGroundSpaceHetES a q) =
      plaquetteGroundSpaceHetES (fun _ ↦ a₀) q := by
    have hspan (t : TV → (Fin 4 → G) → Fin d → ℂ) :
        plaquetteGroundSpaceHetES t q = Submodule.span ℂ (Set.range fun θ ↦
          WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet t q θ)) := by
      rw [plaquetteGroundSpaceHetES, torusLabelledPlaquetteGroundSpaceHet, Submodule.map_span,
        ← Set.range_comp]; rfl
    rw [hspan a, hspan (fun _ ↦ a₀), Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨θ, rfl⟩
      have h1 : Uq (WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet a q θ)) =
          (r : ℂ) • WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet (fun _ ↦ a₀) q θ) :=
        WithLp.ofLp_injective 2 (hweight θ)
      change Uq (WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet a q θ)) ∈ _
      rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, rfl⟩)
    · rintro _ ⟨θ, rfl⟩
      have h1 : Uq (WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet a q θ)) =
          (r : ℂ) • WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet (fun _ ↦ a₀) q θ) :=
        WithLp.ofLp_injective 2 (hweight θ)
      have hmem : (r : ℂ)⁻¹ • Uq (WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet a q θ)) ∈
          Submodule.span ℂ (Set.range (Uq.toLinearMap ∘ fun θ' ↦
            WithLp.toLp 2 (torusLabelledPlaquetteOpenWeightHet a q θ'))) :=
        Submodule.smul_mem _ (r : ℂ)⁻¹ (Submodule.subset_span ⟨θ, rfl⟩)
      rw [h1, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        one_smul] at hmem
      exact hmem
  have hsub_orth : Submodule.map Uq.toLinearMap (plaquetteGroundSpaceHetES a q)ᗮ =
      (plaquetteGroundSpaceHetES (fun _ ↦ a₀) q)ᗮ := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨x, hx, rfl⟩ z hz
      rw [← hsub] at hz; rcases hz with ⟨w, hw, rfl⟩
      have hin : ⟪Uq w, Uq x⟫_ℂ = ⟪w, x⟫_ℂ := Uq.inner_map_map w x
      simpa [hin] using hx w hw
    · intro hy; refine ⟨Uq.symm y, fun w hw ↦ ?_, Uq.apply_symm_apply y⟩
      have h1 := hy (Uq w) (hsub ▸ ⟨w, hw, rfl⟩)
      have hin : ⟪Uq w, Uq (Uq.symm y)⟫_ℂ = ⟪w, Uq.symm y⟫_ℂ := Uq.inner_map_map w (Uq.symm y)
      rw [Uq.apply_symm_apply] at hin; rw [← hin]; exact h1
  apply Matrix.toEuclideanLin.injective
  change Matrix.toEuclideanLin (Wq * torusLabelledPlaquetteProjectorHet a q * Wqᴴ) =
    Matrix.toEuclideanLin (torusLabelledPlaquetteProjectorHet (fun _ ↦ a₀) q)
  ext1 y
  simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, torusLabelledPlaquetteProjectorHet,
    Submodule.toEuclideanLin_starProjectionMatrix]
  have hmapP :=
    Uq.toLinearIsometry.map_starProjection (plaquetteGroundSpaceHetES a q)ᗮ (Uq.symm y)
  refine hmapP.trans ?_
  change (Submodule.map Uq.toLinearMap (plaquetteGroundSpaceHetES a q)ᗮ).starProjection
    (Uq (Uq.symm y)) = _
  rw [Uq.apply_symm_apply]
  exact congrArg (fun K : Submodule ℂ _ ↦ K.starProjection y) hsub_orth

/-- **Exact depth-0 disorder removal on literal `2 × 2` plaquette parents (`width, height ≥ 2`):**
there is a product of on-site unitaries `W_f = ⨂_v W_a(v)` conjugating the heterogeneous canonical
`2 × 2` plaquette parent Hamiltonian `H^{plaq}(a)` term-by-term onto the homogeneous fixed-point
Hamiltonian `H^{plaq}(a₀)`, yielding exact `charpoly` and `spectrum ℂ` equality, positivity,
frustration-freeness, and `ker H^{plaq}(a) = G(a)`. Source: SCP10, Section 5 and Obs. 6.6. -/
theorem exists_onSiteUnitary_conj_torusLabelledPlaquetteHamiltonianHet
    (a : TV → (Fin 4 → G) → Fin d → ℂ) (ha : ∀ v, RegIso (a v))
    (a₀ : (Fin 4 → G) → Fin d → ℂ) (ha₀ : RegIso a₀) :
    ∃ Wa : TV → Matrix.unitaryGroup (Fin d) ℂ,
      let Wf : Matrix (TV → Fin d) (TV → Fin d) ℂ :=
        Matrix.piKronecker fun v : TV ↦ (Wa v : Matrix (Fin d) (Fin d) ℂ)
      let Ha := torusLabelledPlaquetteHamiltonianHet a
      let H₀ := torusLabelledPlaquetteHamiltonianHet (fun _ ↦ a₀)
      Wf ∈ Matrix.unitaryGroup (TV → Fin d) ℂ ∧
        (∀ q : TV,
          let Wq : Matrix (RP (PR q)) (RP (PR q)) ℂ :=
            Matrix.piKronecker fun v : PR q ↦ (Wa v.val : Matrix (Fin d) (Fin d) ℂ)
          Wq * torusLabelledPlaquetteProjectorHet a q * Wqᴴ =
            torusLabelledPlaquetteProjector (fun t r d' l ↦ a₀ ![t, r, d', l]) q) ∧
        (∀ q : TV,
          Wf * (torusLabelledPlaquetteInteractionHet a).term q * Wfᴴ =
            (torusLabelledPlaquetteInteractionHet (fun _ ↦ a₀)).term q) ∧
        Wf * Ha * Wfᴴ = H₀ ∧
        Ha.charpoly = H₀.charpoly ∧
        spectrum ℂ Ha = spectrum ℂ H₀ ∧
        Ha.PosSemidef ∧
        (torusLabelledPlaquetteInteractionHet a).IsFrustrationFree ∧
        (Matrix.toEuclideanLin Ha).ker = torusCommutingClosureSubspaceHet a := by
  classical
  choose c hc ha_gram using fun v ↦ (ha v).exists_regularSiteGram
  obtain ⟨c₀, hc₀, ha₀_gram⟩ := ha₀.exists_regularSiteGram
  choose Wa hWa using fun v ↦
    exists_singleSiteGramUnitary (hc v) hc₀ (ha_gram v) ha₀_gram
  let Wf : Matrix (TV → Fin d) (TV → Fin d) ℂ :=
    Matrix.piKronecker fun v : TV ↦ (Wa v : Matrix (Fin d) (Fin d) ℂ)
  have hWf_mem : Wf ∈ Matrix.unitaryGroup (TV → Fin d) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun v ↦ (Wa v).property
  have hWf_ub : Wf.IsUnitaryBetween := isUnitaryBetween_of_mem_unitaryGroup hWf_mem
  have hloc := piKronecker_mul_torusLabelledPlaquetteProjectorHet_mul_conjTranspose
    (a := a) (a₀ := a₀) hc hc₀ Wa hWa
  have hterm (q : TV) :
      Wf * (torusLabelledPlaquetteInteractionHet a).term q * Wfᴴ =
        (torusLabelledPlaquetteInteractionHet (fun _ ↦ a₀)).term q := by
    let Wq : Matrix (RP (PR q)) (RP (PR q)) ℂ :=
      Matrix.piKronecker fun v : PR q ↦ (Wa v.val : Matrix (Fin d) (Fin d) ℂ)
    have hWq_ub : Wq.IsUnitaryBetween :=
      isUnitaryBetween_of_mem_unitaryGroup
        (Matrix.piKronecker_mem_unitaryGroup fun v : PR q ↦ (Wa v.val).property)
    have hint : Wq * torusLabelledPlaquetteProjectorHet a q =
        torusLabelledPlaquetteProjectorHet (fun _ ↦ a₀) q * Wq := by
      calc Wq * torusLabelledPlaquetteProjectorHet a q =
            (Wq * torusLabelledPlaquetteProjectorHet a q * Wqᴴ) * Wq := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hWq_ub.1, Matrix.mul_one]
        _ = torusLabelledPlaquetteProjectorHet (fun _ ↦ a₀) q * Wq := by rw [hloc q]; rfl
    have hmul := ManyBody.piKronecker_mul_place (X := fun _ : TV ↦ Fin d)
      (fun v ↦ (Wa v : Matrix (Fin d) (Fin d) ℂ)) hint
    rw [torusLabelledPlaquetteInteractionHet_term, torusLabelledPlaquetteInteractionHet_term,
      hmul, Matrix.mul_assoc, hWf_ub.2, Matrix.mul_one]
  have hHam : Wf * torusLabelledPlaquetteHamiltonianHet a * Wfᴴ =
      torusLabelledPlaquetteHamiltonianHet (fun _ ↦ a₀) := by
    simp only [torusLabelledPlaquetteHamiltonianHet, ManyBody.LocalInteraction.hamiltonian,
      Matrix.mul_sum, Matrix.sum_mul, hterm]
  have hHa_eq : torusLabelledPlaquetteHamiltonianHet a =
      Wfᴴ * torusLabelledPlaquetteHamiltonianHet (fun _ ↦ a₀) * Wf := by
    rw [← hHam]
    calc torusLabelledPlaquetteHamiltonianHet a
        = (Wfᴴ * Wf) * torusLabelledPlaquetteHamiltonianHet a * (Wfᴴ * Wf) := by
            rw [hWf_ub.1, Matrix.one_mul, Matrix.mul_one]
      _ = Wfᴴ * (Wf * torusLabelledPlaquetteHamiltonianHet a * Wfᴴ) * Wf := by
            simp only [Matrix.mul_assoc]
  have hterm_psd (t : TV → (Fin 4 → G) → Fin d → ℂ) (q : TV) :
      ((torusLabelledPlaquetteInteractionHet t).term q).PosSemidef :=
    torusLabelledPlaquetteInteractionHet_term_posSemidef t q
  have hHa_psd : (torusLabelledPlaquetteHamiltonianHet a).PosSemidef := by
    change (∑ q : TV, (torusLabelledPlaquetteInteractionHet a).term q).PosSemidef
    have hsum : ∀ s : Finset TV,
        (∑ q ∈ s, (torusLabelledPlaquetteInteractionHet a).term q).PosSemidef := by
      intro s
      refine Finset.induction_on s (by simpa using Matrix.PosSemidef.zero) fun q t hq ih ↦ ?_
      rw [Finset.sum_insert hq]
      exact (hterm_psd a q).add ih
    exact hsum Finset.univ
  have ha₀Inj := ha₀.torusLegRep_of_regularFourLeg.toIsGInjective
  have hH₀_eq : torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀) =
      (ManyBody.Interaction.ofPlace (X := fun _ : TV ↦ Fin d) PR
        (torusLabelledPlaquetteProjector (fun t r d' l ↦ a₀ ![t, r, d', l]))).hamiltonian := rfl
  have hker0 :
      (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker =
      torusCommutingClosureSubspaceHet (fun _ : TV ↦ a₀) := by
    have h0 :
        (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker =
        Submodule.map (WithLp.linearEquiv 2 ℂ ((TV → Fin d) → ℂ)).symm.toLinearMap
          (Matrix.mulVecLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker := by
      ext ψ; exact ⟨fun h ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h, rfl⟩,
        fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩
    rw [h0, hH₀_eq, ha₀Inj.torusLabelledPlaquetteParentKernel_eq_commutingClosureSpan
      (torusLabelledPlaquetteProjector (fun t r d' l ↦ a₀ ![t, r, d', l]))
      (fun q ↦ isTorusLabelledPlaquetteParent_projector _ q),
      Submodule.map_span, ← Set.range_comp]; rfl
  let Uf := onSiteUnitary Wa
  have hker_a : (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet a)).ker =
      torusCommutingClosureSubspaceHet a := by
    have hmap_ker : Submodule.map Uf.toLinearMap
        (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet a)).ker =
        (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet (fun _ ↦ a₀))).ker := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx, rfl⟩; apply WithLp.ofLp_injective 2
        have hx' : torusLabelledPlaquetteHamiltonianHet a *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
        change torusLabelledPlaquetteHamiltonianHet (fun _ ↦ a₀) *ᵥ (Wf *ᵥ x.ofLp) = 0
        rw [← hHam, Matrix.mulVec_mulVec, Matrix.mul_assoc (Wf * _), hWf_ub.1, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
      · intro hy; refine ⟨Uf.symm y, ?_, Uf.apply_symm_apply y⟩
        apply WithLp.ofLp_injective 2
        have hy' : torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀) *ᵥ y.ofLp = 0 :=
          congrArg WithLp.ofLp hy
        change torusLabelledPlaquetteHamiltonianHet a *ᵥ (Wfᴴ *ᵥ y.ofLp) = 0
        rw [hHa_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc (Wfᴴ * _), hWf_ub.2, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_zero]
    have hmap_cl : Submodule.map Uf.toLinearMap (torusCommutingClosureSubspaceHet a) =
        torusCommutingClosureSubspaceHet (fun _ ↦ a₀) := by
      let R : ℝ := ∏ v : TV, Real.sqrt (c v / c₀)
      have hR : 0 < R := Finset.prod_pos fun v _ ↦ Real.sqrt_pos.mpr (div_pos (hc v) hc₀)
      unfold torusCommutingClosureSubspaceHet
      rw [Submodule.map_span, ← Set.range_comp]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨p, rfl⟩
        change Uf (torusGClosureHet a p.val.1 p.val.2) ∈ _
        rw [onSiteUnitary_torusGClosureHet a a₀ Wa (fun v ↦ Real.sqrt (c v / c₀)) hWa]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
      · rintro _ ⟨p, rfl⟩
        have h1 := onSiteUnitary_torusGClosureHet a a₀ Wa (fun v ↦ Real.sqrt (c v / c₀)) hWa
          p.val.1 p.val.2
        have hmem : (R : ℂ)⁻¹ • Uf (torusGClosureHet a p.val.1 p.val.2) ∈
            Submodule.span ℂ (Set.range (Uf.toLinearMap ∘ fun p' : {p : G × G // Commute p.1 p.2} ↦
              torusGClosureHet a p'.val.1 p'.val.2)) :=
          Submodule.smul_mem _ (R : ℂ)⁻¹ (Submodule.subset_span ⟨p, rfl⟩)
        rw [h1] at hmem
        change (R : ℂ)⁻¹ • (R : ℂ) • _ ∈ _ at hmem
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul] at hmem
        exact hmem
    ext x; have hx := SetLike.ext_iff.mp (hmap_ker.trans (hker0.trans hmap_cl.symm)) (Uf x)
    simp only [Submodule.mem_map] at hx
    exact ⟨fun h ↦ by obtain ⟨x', hx', hxx⟩ := hx.mp ⟨x, h, rfl⟩; exact Uf.injective hxx ▸ hx',
      fun h ↦ by obtain ⟨x', hx', hxx⟩ := hx.mpr ⟨x, h, rfl⟩; exact Uf.injective hxx ▸ hx'⟩
  have hff : (torusLabelledPlaquetteInteractionHet a).IsFrustrationFree := by
    have hne : (torusLabelledPlaquetteInteractionHet a).zeroSpace ≠ ⊥ := by
      have hfin0 : 0 < Module.finrank ℂ
          (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker := by
        rw [show
            (Matrix.toEuclideanLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker =
            Submodule.map (WithLp.linearEquiv 2 ℂ ((TV → Fin d) → ℂ)).symm.toLinearMap
              (Matrix.mulVecLin (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker by
            ext ψ; exact ⟨fun h ↦ ⟨ψ.ofLp, congrArg WithLp.ofLp h, rfl⟩,
              fun ⟨_, hx, hψ⟩ ↦ hψ ▸ congrArg (WithLp.toLp 2) hx⟩,
          LinearEquiv.finrank_map_eq, hH₀_eq,
          ha₀Inj.finrank_torusLabelledPlaquetteParentKernel
            (torusLabelledPlaquetteProjector (fun t r d' l ↦ a₀ ![t, r, d', l]))
            (fun q ↦ isTorusLabelledPlaquetteParent_projector _ q)]
        have : Nonempty (CommutingPairConjugacyClass G) :=
          ⟨⟨pairConjugacyClass G (1, 1), Commute.one_left 1⟩⟩
        exact Nat.card_pos
      have hne0 : (Matrix.toEuclideanLin
          (torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀))).ker ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hfin0; exact lt_irrefl 0 hfin0
      obtain ⟨ψ₀, hψ₀, hψ₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
      have hψ₀' : torusLabelledPlaquetteHamiltonianHet (fun _ : TV ↦ a₀) *ᵥ ψ₀.ofLp = 0 :=
        congrArg WithLp.ofLp hψ₀
      have hψa_ker : torusLabelledPlaquetteHamiltonianHet a *ᵥ (Uf.symm ψ₀).ofLp = 0 := by
        change torusLabelledPlaquetteHamiltonianHet a *ᵥ (Wfᴴ *ᵥ ψ₀.ofLp) = 0
        rw [hHa_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc (Wfᴴ * _), hWf_ub.2, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hψ₀', Matrix.mulVec_zero]
      rw [Submodule.ne_bot_iff]
      refine ⟨Uf.symm ψ₀, ManyBody.Interaction.mem_zeroSpace_iff.mpr fun q ↦ ?_,
        fun h0 ↦ hψ₀ne (Uf.symm.injective (h0.trans (map_zero Uf.symm).symm))⟩
      have hsum0 : ∑ q' : TV, star (Uf.symm ψ₀).ofLp ⬝ᵥ
          ((torusLabelledPlaquetteInteractionHet a).term q' *ᵥ (Uf.symm ψ₀).ofLp) = 0 := by
        rw [← dotProduct_sum, ← Matrix.sum_mulVec]
        change star (Uf.symm ψ₀).ofLp ⬝ᵥ
          (torusLabelledPlaquetteHamiltonianHet a *ᵥ (Uf.symm ψ₀).ofLp) = 0
        rw [hψa_ker, dotProduct_zero]
      have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
        (hterm_psd a q').dotProduct_mulVec_nonneg (Uf.symm ψ₀).ofLp).mp hsum0 q (Finset.mem_univ q)
      exact (hterm_psd a q).dotProduct_mulVec_zero_iff.mp hq0
    exact ManyBody.Interaction.isFrustrationFree_of_zeroSpace_ne_bot (hterm_psd a) hne
  exact ⟨Wa, hWf_mem, hloc, hterm, hHam,
    (charpoly_conj_of_isUnitaryBetween hWf_ub _).symm.trans (congrArg Matrix.charpoly hHam),
    (spectrum_conj_of_isUnitaryBetween hWf_ub _).symm.trans (congrArg (spectrum ℂ) hHam),
    hHa_psd, hff, hker_a⟩

end DepthZeroDisorderRemoval

end TNLean.PEPS
