/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.PartialTrace
public import QICLean.Channel.Basic
public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
public import TNLean.QCA.QuasiLocal.QuasiLocalTranslation
public import TNLean.QCA.State.StateSpace
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.BoundedRank.MatsuiTheorem
import TNLean.MPS.ParentHamiltonian.Stationary.GVBSMinimalGenerators
import TNLean.QCA.State.AncillaRestriction

/-!
# Finitely correlated states

A channel \(\mathbb E:M_D\to M_D\otimes M_d\) and a density matrix \(\Lambda\) with
\(\operatorname{tr}_B\mathbb E(\Lambda)=\Lambda\) define a translation-invariant state of the
infinite chain of \(d\)-level systems. Its density matrix on \(n\) consecutive sites is
\(\rho_n=\operatorname{tr}_A\mathbb E^n(\Lambda)\), where every application of \(\mathbb E\) adds
one site.

The state is obtained from Kraus operators \(K_k\) of \(\mathbb E\). The matrices \(A_{(s,k)}\)
with the entries \((K_k)_{(i,s),j}\) generate a state of the chain whose sites carry in addition
the index \(k\), and the restriction to the index \(s\) has the density matrices \(\rho_n\).

If the finitely correlated state is pure, then the additional indices of an interval can be fixed
without changing it. So its density matrices have rank at most \(D^2\), and the state is generated
by a normal tensor.

## References

* [Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, lines 263–301]
* [Fannes, Nachtergaele, Werner, *Finitely correlated states on quantum spin chains*, 1992]
-/

@[expose] public section

open Matrix SpinChain MPTensor
open SpinSystem (quasiLocalTranslation)
open scoped ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- The matrix \(\mathbb E^n(\Lambda)\) on the ancilla and \(n\) sites: \(\mathbb E\) acts
repeatedly on the ancilla, and every application adds a site on the left. Source:
arXiv:quant-ph/0608197, lines 268–281. -/
noncomputable def iteratedSiteChannel
    (𝔼 : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ) :
    (n : ℕ) → Matrix (Fin D × Cfg d n) (Fin D × Cfg d n) ℂ
  | 0 => Matrix.of fun x y ↦ Λ x.1 y.1
  | n + 1 => Matrix.of fun x y ↦
      𝔼 (Matrix.of fun i j ↦ iteratedSiteChannel 𝔼 Λ n (i, Fin.tail x.2) (j, Fin.tail y.2))
        (x.1, x.2 0) (y.1, y.2 0)

/-- The density matrix \(\rho_n=\operatorname{tr}_A\mathbb E^n(\Lambda)\) of \(n\) sites.
Source: arXiv:quant-ph/0608197, lines 275–281. -/
noncomputable def finitelyCorrelatedDensity
    (𝔼 : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (Λ : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) : Matrix (Cfg d n) (Cfg d n) ℂ :=
  partialTraceLeft (iteratedSiteChannel 𝔼 Λ n)

/-- The matrices of the purely generated state: \(s\) is the state of the site and \(k\) the label
of the Kraus operator. -/
private def krausTensor {r : ℕ} (K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ) :
    MPTensor (Fin d × Fin r) (Fin D) :=
  fun q ↦ (K q.2).submatrix (fun i ↦ (i, q.1)) id

/-- The word in the matrices of `krausTensor` for the sites \(\sigma\) and the labels \(c\). -/
private noncomputable def krausWord {r n : ℕ} (K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ)
    (σ : Cfg d n) (c : Fin n → Fin r) : Matrix (Fin D) (Fin D) ℂ :=
  Kraus.evalWord (krausTensor K) (List.ofFn fun i ↦ (σ i, c i))

private lemma iteratedSiteChannel_apply {r : ℕ} {K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ}
    {𝔼 : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ}
    (hK : ∀ X, 𝔼 X = ∑ k, K k * X * (K k)ᴴ) (Λ : Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (σ τ : Cfg d n) (i j : Fin D) :
    iteratedSiteChannel 𝔼 Λ n (i, σ) (j, τ) =
      (∑ c : Fin n → Fin r, krausWord K σ c * Λ * (krausWord K τ c)ᴴ) i j := by
  induction n generalizing i j with
  | zero => simp [iteratedSiteChannel, krausWord]
  | succ n ih =>
    have h1 (σ : Cfg d (n + 1)) (k : Fin r) (c : Fin n → Fin r) :
        krausWord K σ (Fin.cons k c) = krausTensor K (σ 0, k) * krausWord K (Fin.tail σ) c := by
      simp [krausWord, List.ofFn_succ, Kraus.evalWord_cons, Fin.tail]
    change 𝔼 (Matrix.of fun i j ↦ iteratedSiteChannel 𝔼 Λ n (i, Fin.tail σ) (j, Fin.tail τ))
      (i, σ 0) (j, τ 0) = _
    rw [show (Matrix.of fun i j ↦ iteratedSiteChannel 𝔼 Λ n (i, Fin.tail σ) (j, Fin.tail τ)) =
      ∑ c : Fin n → Fin r, krausWord K (Fin.tail σ) c * Λ * (krausWord K (Fin.tail τ) c)ᴴ from
        Matrix.ext fun i j ↦ ih _ _ _ _, hK, Matrix.sum_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin r).sum_comp, Fintype.sum_prod_type,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (krausTensor K (σ 0, k) * (∑ c : Fin n → Fin r,
      krausWord K (Fin.tail σ) c * Λ * (krausWord K (Fin.tail τ) c)ᴴ) *
        (krausTensor K (τ 0, k))ᴴ) i j = _
    refine congrArg (fun Z : Matrix (Fin D) (Fin D) ℂ ↦ Z i j) ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change _ = krausWord K σ (Fin.cons k c) * Λ * (krausWord K τ (Fin.cons k c))ᴴ
    rw [h1, h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private lemma observableInsertionExpectation_ancillaObservable {r n : ℕ}
    (K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ) {Λ : Matrix (Fin D) (Fin D) ℂ}
    (hΛ : Λ.trace = 1) (X : Matrix (Cfg d n) (Cfg d n) ℂ) (g : (Fin n → Fin r) → ℂ) :
    observableInsertionExpectation (krausTensor K) Λ (ancillaObservable X g) =
      ((Matrix.of fun σ τ ↦
        ∑ c, g c * (krausWord K σ c * Λ * (krausWord K τ c)ᴴ).trace) * X).trace := by
  classical
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin d) fun _ ↦ Fin r
  have hsum (F : (Fin n → Fin d × Fin r) → ℂ) :
      ∑ x, F x = ∑ σ : Cfg d n, ∑ c : Fin n → Fin r, F fun i ↦ (σ i, c i) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  rw [observableInsertionExpectation, hΛ, div_one, physicalObservableTransfer_apply,
    Matrix.trace_sum, hsum]
  simp only [Matrix.trace_sum, Matrix.trace_smul, hsum fun x ↦ _ • Matrix.trace _]
  change _ = ∑ σ : Cfg d n, ∑ τ : Cfg d n,
    (∑ c, g c * (krausWord K σ c * Λ * (krausWord K τ c)ᴴ).trace) * X τ σ
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ∑ c' : Fin n → Fin r, (X τ σ * if c' = c then g c' else 0) *
    (krausWord K σ c * Λ * (krausWord K τ c')ᴴ).trace = _
  rw [Finset.sum_eq_single c (fun c' _ h ↦ by rw [ite_eq_right h, mul_zero, zero_mul])
    fun h ↦ absurd (Finset.mem_univ c) h, ite_eq_left rfl]
  ring

/-- Two states of the chain with the same values on the observables of all intervals are equal. -/
private lemma eq_of_forall_interval {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {φ ψ : QuasiLocalAlgebra α →L[ℂ] ℂ}
    (h : ∀ (a : ℤ) (n : ℕ) (X : Matrix (Fin n → α) (Fin n → α) ℂ),
      φ (quasiLocalIntervalObservable α a n X) = ψ (quasiLocalIntervalObservable α a n X)) :
    φ = ψ := by
  refine DFunLike.coe_injective ((SpinSystem.denseRange_algebraicToQuasiLocal _).equalizer
    φ.continuous ψ.continuous (funext fun x ↦ ?_))
  induction x using DirectLimit.induction with
  | _ Λ X =>
    obtain ⟨a, n, hΛ⟩ := exists_subset_finiteChainRegion Λ
    have := h a n (intervalCoordinates α a n (SpinSystem.localInclusion hΛ X))
    rw [quasiLocalIntervalObservable_apply, StarAlgEquiv.symm_apply_apply,
      SpinSystem.quasiLocalObservable_localInclusion] at this
    exact this

variable {𝔼 : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ}
  {Λ : Matrix (Fin D) (Fin D) ℂ}

/-- The matrices of the Kraus operators generate a state of the chain with additional indices. -/
private lemma exists_purely_generated [NeZero d] (h𝔼 : IsChannel 𝔼) (hΛ : Λ.PosSemidef)
    (htr : Λ.trace = 1) (hfix : partialTraceRight (𝔼 Λ) = Λ) :
    ∃ (r : ℕ) (_ : NeZero r) (K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ),
      (∀ X, 𝔼 X = ∑ k, K k * X * (K k)ᴴ) ∧
      ∃ φ ∈ quasiLocalStateSpace (Fin d × Fin r),
        ∀ (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ) (g : (Fin n → Fin r) → ℂ),
          φ (quasiLocalIntervalObservable (Fin d × Fin r) a n (ancillaObservable X g)) =
            ((Matrix.of fun σ τ ↦
              ∑ c, g c * (krausWord K σ c * Λ * (krausWord K τ c)ᴴ).trace) * X).trace := by
  obtain ⟨r, K, hK⟩ := h𝔼.cp
  have hr : NeZero r := ⟨by
    rintro rfl
    have := h𝔼.tp Λ
    rw [hK, htr] at this
    simp at this⟩
  have hsum (F : Fin d × Fin r → Matrix (Fin D) (Fin D) ℂ) :
      ∑ q, F q = ∑ k, ∑ s, F (s, k) := Fintype.sum_prod_type_right F
  have hTP : ∑ q, (krausTensor K q)ᴴ * krausTensor K q = 1 := by
    have h1 : ∑ k, (K k)ᴴ * K k = 1 := Matrix.ext_iff_trace_mul_right.mpr fun X ↦ by
      rw [Matrix.one_mul, ← h𝔼.tp X, hK, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.trace_mul_cycle (K k), Matrix.mul_assoc]
    rw [hsum, ← h1]
    refine Finset.sum_congr rfl fun k _ ↦ Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
    rfl
  have hfix' : Kraus.mapLM (krausTensor K) Λ = Λ := by
    rw [Kraus.mapLM_apply, Kraus.map, hsum]
    refine Matrix.ext fun i j ↦ ?_
    conv_rhs => rw [← hfix, partialTraceRight_apply, hK]
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    rfl
  have h1 : Λ.trace ≠ 0 := by rw [htr]; exact one_ne_zero
  refine ⟨r, hr, K, hK, quasiLocalExpectation (krausTensor K) hTP hΛ hfix' h1,
    quasiLocalExpectation_isState _ hTP hΛ hfix' h1, fun a n X g ↦ ?_⟩
  rw [quasiLocalExpectation_quasiLocalIntervalObservable,
    observableInsertionExpectation_ancillaObservable K htr]

private lemma finitelyCorrelatedDensity_eq {r : ℕ}
    {K : Fin r → Matrix (Fin D × Fin d) (Fin D) ℂ} (hK : ∀ X, 𝔼 X = ∑ k, K k * X * (K k)ᴴ)
    (n : ℕ) : finitelyCorrelatedDensity 𝔼 Λ n = Matrix.of fun σ τ ↦
      ∑ c : Fin n → Fin r, (1 : (Fin n → Fin r) → ℂ) c *
        (krausWord K σ c * Λ * (krausWord K τ c)ᴴ).trace := by
  ext σ τ
  simp only [finitelyCorrelatedDensity, partialTraceLeft_apply, iteratedSiteChannel_apply hK,
    Pi.one_apply, one_mul, Matrix.of_apply, ← Matrix.trace_sum]
  rfl

/-- **Finitely correlated states.** A channel \(\mathbb E:M_D\to M_D\otimes M_d\) and a density
matrix \(\Lambda\) with \(\operatorname{tr}_B\mathbb E(\Lambda)=\Lambda\) define a unique state of
the infinite chain whose density matrix on every interval of \(n\) sites is
\(\operatorname{tr}_A\mathbb E^n(\Lambda)\).

The ancilla is the first tensor factor, as in the source, where \(\mathbb E\) maps into
\(B(H_A\otimes H_B)\). A new site is put directly after the ancilla and before the sites already
present. So successive applications of \(\mathbb E\) add sites from right to left, and
\(\operatorname{tr}_B\) in \(\operatorname{tr}_B\mathbb E(\Lambda)=\Lambda\) removes the leftmost
site. Source: arXiv:quant-ph/0608197, lines 263–281. -/
theorem existsUnique_finitelyCorrelatedState [NeZero d] (h𝔼 : IsChannel 𝔼) (hΛ : Λ.PosSemidef)
    (htr : Λ.trace = 1) (hfix : partialTraceRight (𝔼 Λ) = Λ) :
    ∃! ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ, ω ∈ quasiLocalStateSpace (Fin d) ∧
      ∀ (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
        ω (quasiLocalIntervalObservable (Fin d) a n X) =
          (finitelyCorrelatedDensity 𝔼 Λ n * X).trace := by
  obtain ⟨r, hr, K, hK, φ, hφ, h⟩ := exists_purely_generated h𝔼 hΛ htr hfix
  obtain ⟨ω, hω, h'⟩ := exists_restriction_of_ancillas φ hφ
  refine ⟨ω, ⟨hω, fun a n X ↦ ?_⟩, fun ω' ⟨_, h2⟩ ↦ eq_of_forall_interval fun a n X ↦ ?_⟩
  · rw [h', h, finitelyCorrelatedDensity_eq hK]
  · rw [h2, h', h, finitelyCorrelatedDensity_eq hK]

/-- A state with the same density matrices on all intervals of equal length is invariant under
translations. In particular a finitely correlated state is.
Source: arXiv:quant-ph/0608197, lines 267–268. -/
theorem quasiLocalTranslation_eq_of_forall_interval [NeZero d]
    {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ} {ρ : (n : ℕ) → Matrix (Cfg d n) (Cfg d n) ℂ}
    (h : ∀ (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
      ω (quasiLocalIntervalObservable (Fin d) a n X) = (ρ n * X).trace)
    (b : ℤ) (x : QuasiLocalAlgebra (Fin d)) : ω (quasiLocalTranslation ℤ (Fin d) b x) = ω x := by
  refine DFunLike.congr_fun (eq_of_forall_interval (ψ := ω)
    (φ := ω.comp ⟨(quasiLocalTranslation ℤ (Fin d) b).toAlgEquiv.toLinearMap,
      (SpinSystem.quasiLocalTranslation_isometry ℤ (Fin d) b).continuous⟩) fun a n X ↦ ?_) x
  change ω (quasiLocalTranslation ℤ (Fin d) b _) = _
  rw [quasiLocalTranslation_quasiLocalIntervalObservable_eq, h, h]

/-- **Pure finitely correlated states are purely generated.** The state defined by a channel
\(\mathbb E\) and a density matrix \(\Lambda\) is pure if and only if it is generated by a normal
tensor \(B\) with \(\sum_sB_s^\dagger B_s=1\) and a positive definite fixed point of trace one. The
bond dimension of \(B\) is then at most \(D\). The transfer map of such a tensor has no eigenvalue
of modulus one except one, which is simple. Source: arXiv:quant-ph/0608197, lines 299–301;
Fannes--Nachtergaele--Werner (1992). -/
theorem isPureQuasiLocalState_finitelyCorrelated_iff [NeZero d] (h𝔼 : IsChannel 𝔼)
    (hΛ : Λ.PosSemidef) (htr : Λ.trace = 1) (hfix : partialTraceRight (𝔼 Λ) = Λ)
    {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hω : ∀ (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
      ω (quasiLocalIntervalObservable (Fin d) a n X) =
        (finitelyCorrelatedDensity 𝔼 Λ n * X).trace) :
    IsPureQuasiLocalState (Fin d) ω ↔
      ∃ (D₀ : ℕ) (_ : 0 < D₀) (_ : D₀ ≤ D) (B : MPSTensor d D₀)
        (σ : Matrix (Fin D₀) (Fin D₀) ℂ) (hTP : ∑ s, (B s)ᴴ * B s = 1) (hσ : σ.PosDef)
        (hTr : σ.trace = 1) (hFix : Kraus.mapLM B σ = σ), Kraus.IsNormal B ∧
        quasiLocalExpectation B hTP hσ.posSemidef hFix (by rw [hTr]; exact one_ne_zero) = ω := by
  constructor
  · intro hPure
    obtain ⟨r, hr, K, hK, φ, hφ, h⟩ := exists_purely_generated h𝔼 hΛ htr hfix
    have hres (a : ℤ) (n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ) :
        ω (quasiLocalIntervalObservable (Fin d) a n X) =
          φ (quasiLocalIntervalObservable (Fin d × Fin r) a n (ancillaObservable X 1)) := by
      rw [hω, h, finitelyCorrelatedDensity_eq hK]
    have hrank (n : ℕ) : ∃ σ : Matrix (Cfg d n) (Cfg d n) ℂ, σ.rank ≤ D ^ 2 ∧
        ∀ X, ω (quasiLocalIntervalObservable (Fin d) 0 n X) = (σ * X).trace := by
      obtain ⟨c, q, hq, hc⟩ := exists_ancilla_configuration_of_isPure hφ hPure hres 0 n
      let M : Matrix (Cfg d n) (Fin D × Fin D) ℂ :=
        Matrix.of fun σ x ↦ (krausWord K σ c * Λ) x.1 x.2
      let N : Matrix (Cfg d n) (Fin D × Fin D) ℂ := Matrix.of fun σ x ↦ krausWord K σ c x.1 x.2
      have hMN : M * Nᴴ = Matrix.of fun σ τ ↦ ∑ c', (Pi.single c 1 : (Fin n → Fin r) → ℂ) c' *
          (krausWord K σ c' * Λ * (krausWord K τ c')ᴴ).trace := by
        ext σ τ
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Matrix.of_apply]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
        rfl
      refine ⟨q⁻¹ • (M * Nᴴ), ?_, fun X ↦ ?_⟩
      · rw [← Matrix.smul_mul]
        refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq ?_)
        simp [sq]
      · rw [hMN, Matrix.smul_mul, Matrix.trace_smul, ← h 0 n X, hc, smul_eq_mul,
          inv_mul_cancel_left₀ hq]
    obtain ⟨D₀, hD₀, B, σ, hTP, hσ, hTr, hFix, hle, hB, hEq⟩ :=
      TNLean.MPS.ParentHamiltonian.exists_normal_generators_of_isPure hPure
        (quasiLocalTranslation_eq_of_forall_interval hω)
        (Filter.Eventually.of_forall hrank).frequently
    exact ⟨D₀, hD₀,
      (Nat.pow_le_pow_iff_left two_ne_zero).mp hle, B, σ, hTP, hσ, hTr, hFix, hB.isNormal,
      hEq⟩
  · rintro ⟨D₀, hD₀, -, B, σ, hTP, hσ, hTr, hFix, hB, rfl⟩
    exact (isPureQuasiLocalState_iff_exists_isNormal_generators B hTP hσ.posSemidef hFix _).2
      ⟨D₀, hD₀, le_rfl, B, σ, hTP, hσ, hTr, hFix, hB, rfl⟩

end MPSTensor
