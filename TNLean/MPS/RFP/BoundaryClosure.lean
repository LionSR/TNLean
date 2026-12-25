/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTOrthogonality
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.GroundSpace

/-!
# Two-region expectations of a chain closed by a boundary matrix

The two-region expectation of arXiv:1606.00608, lines 490--496, depends on the tensor only
through its matrix product vector. If the vector of `A` on the whole chain is
`σ ↦ tr(B^σ C)` for another tensor `B` and a boundary matrix `C`, then
$$\langle O_1 O_2\rangle_A
  = \operatorname{tr}\bigl(\mathbb E_{O_2}\,\mathbb E^{n_2}\,\mathbb E_{O_1}\,\mathbb E^{n_1}
    \circ \mathrm{Ad}_C\bigr), \qquad \mathrm{Ad}_C(X)=CXC^\dagger,$$
with all transfer maps on the right taken for `B`.

A tensor presented by a basis of normal tensors `B_j` with coefficients `c_j(N)` is closed over
`⨁_j B_j` by the scalar-block matrix `⨁_j c_j(N) 1`. The weights and the multiplicities of the
presentation enter only through `C`, so correlation statements for the tensor reduce to the
transfer maps of the direct sum of its basis tensors.

## Main declarations

* `physicalTwoPointExpectation_eq_trace_closure`: the closure formula.
* `isPhysicalCID_of_commute`: commuting letters give physical correlations independent of
  distance, adjacent regions included.
* `sectorClosure`, `groundSpaceMap_sectorClosure`: the closure of a combination of basis vectors.
* `WordTupleSpanTop.exists_physicalObservables_trace_closure`: two observables which read off
  matrix elements of the powers of the transfer map of one basis tensor.

## References

* Cirac, Pérez-García, Schuch, Verstraete, arXiv:1606.00608, lines 437--502 and 1250--1268.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

section Closure

variable {d D D' : ℕ}

/-- The transfer map of a ring with two observed regions, read as an endomorphism of the virtual
matrix algebra: $\mathbb E_{O_2}\mathbb E^{n_2}\mathbb E_{O_1}\mathbb E^{n_1}$
(arXiv:1606.00608, lines 490--496). -/
noncomputable def twoRegionTransfer (B : MPSTensor d D) {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → Fin d) (Fin L₁ → Fin d) ℂ)
    (O₂ : Matrix (Fin L₂ → Fin d) (Fin L₂ → Fin d) ℂ) (n₁ n₂ : ℕ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  physicalObservableTransfer B L₂ O₂ * (Kraus.mapLM B ^ n₂ *
    (physicalObservableTransfer B L₁ O₁ * Kraus.mapLM B ^ n₁))

/-- Conjugation of virtual matrices by a boundary matrix, $X \mapsto CXC^\dagger$. -/
noncomputable def boundaryConj (C : Matrix (Fin D) (Fin D) ℂ) :
    Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  LinearMap.mulLeft ℂ C ∘ₗ LinearMap.mulRight ℂ Cᴴ

@[simp] theorem boundaryConj_apply (C X : Matrix (Fin D) (Fin D) ℂ) :
    boundaryConj C X = C * X * Cᴴ := by
  simp [boundaryConj, Matrix.mul_assoc]

/-- The trace of the inserted transfer map of a chain observable, composed with conjugation by a
boundary matrix, is the expectation of the observable in the vector `σ ↦ tr(B^σ C)`
(arXiv:1606.00608, lines 490--496, for an open chain closed by `C`). -/
theorem trace_physicalObservableTransfer_comp_conj (B : MPSTensor d D) (N : ℕ)
    (O : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) (C : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
      (physicalObservableTransfer B N O * boundaryConj C) =
      ∑ σ, ∑ τ, O τ σ * (groundSpaceMap B N C σ * starRingEnd ℂ (groundSpaceMap B N C τ)) := by
  have hterm (M K : Matrix (Fin D) (Fin D) ℂ) :
      (LinearMap.mulLeft ℂ M ∘ₗ LinearMap.mulRight ℂ Kᴴ) * boundaryConj C =
        LinearMap.mulLeft ℂ (M * C) ∘ₗ LinearMap.mulRight ℂ (K * C)ᴴ := by
    refine LinearMap.ext fun X ↦ ?_
    simp [mul_apply_eq_comp, Matrix.mul_assoc]
  simp only [physicalObservableTransfer, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hterm,
    trace_mulLeft_comp_mulRight, groundSpaceMap_apply, Matrix.trace_conjTranspose,
    smul_eq_mul, RCLike.star_def]

/-- The two inserted transfer maps and the two gaps of the two-region formula form the inserted
transfer map of one observable on the whole chain (arXiv:1606.00608, lines 490--496). -/
theorem physicalObservableTransfer_twoRegion (B : MPSTensor d D) {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → Fin d) (Fin L₁ → Fin d) ℂ)
    (O₂ : Matrix (Fin L₂ → Fin d) (Fin L₂ → Fin d) ℂ) (n₁ n₂ : ℕ) :
    physicalObservableTransfer B (L₂ + n₂ + (L₁ + n₁))
        (appendObservable (appendObservable O₂ 1) (appendObservable O₁ 1)) =
      twoRegionTransfer B O₁ O₂ n₁ n₂ := by
  simp only [physicalObservableTransfer_appendObservable, physicalObservableTransfer_one,
    twoRegionTransfer, mul_assoc]

/-- **Closure formula.** If the vector of `A` on the whole chain is `σ ↦ tr(B^σ C)`, the
two-region expectation of `A` is that of `B` with the chain closed by conjugation by `C`
(arXiv:1606.00608, lines 490--496). -/
theorem physicalTwoPointExpectation_eq_trace_closure (A : MPSTensor d D') (B : MPSTensor d D)
    (C : Matrix (Fin D) (Fin D) ℂ) {L₁ L₂ : ℕ}
    (O₁ : Matrix (Fin L₁ → Fin d) (Fin L₁ → Fin d) ℂ)
    (O₂ : Matrix (Fin L₂ → Fin d) (Fin L₂ → Fin d) ℂ) (n₁ n₂ : ℕ)
    (h : ∀ σ : Fin (L₂ + n₂ + (L₁ + n₁)) → Fin d, mpv A σ = groundSpaceMap B _ C σ) :
    physicalTwoPointExpectation A L₁ L₂ O₁ O₂ n₁ n₂ =
      LinearMap.trace ℂ (Matrix (Fin D) (Fin D) ℂ)
        (twoRegionTransfer B O₁ O₂ n₁ n₂ * boundaryConj C) := by
  have hA := trace_physicalObservableTransfer_comp_conj A (L₂ + n₂ + (L₁ + n₁))
    (appendObservable (appendObservable O₂ 1) (appendObservable O₁ 1)) 1
  have hone (σ : Fin (L₂ + n₂ + (L₁ + n₁)) → Fin d) : groundSpaceMap A _ 1 σ = mpv A σ := by
    simp [groundSpaceMap_apply, mpv_eq, coeff_eq]
  rw [physicalObservableTransfer_twoRegion] at hA
  rw [← physicalObservableTransfer_twoRegion, trace_physicalObservableTransfer_comp_conj]
  have hid : boundaryConj (1 : Matrix (Fin D') (Fin D') ℂ) = 1 := LinearMap.ext fun X ↦ by simp
  simp only [hone, h, hid, mul_one] at hA
  exact hA

/-- **Commuting letters give correlations independent of distance.** If the vectors of `A` are
closures of a tensor `B` whose matrices commute, then the transfer map of `B` commutes with every
inserted transfer map, so the two gaps enter the two-region expectation only through their sum.
Adjacent regions are included (arXiv:1606.00608, Definition 3.3, lines 437--445). -/
theorem isPhysicalCID_of_commute (A : MPSTensor d D') (B : MPSTensor d D)
    (hB : ∀ i j, Commute (B i) (B j)) (C : ℕ → Matrix (Fin D) (Fin D) ℂ)
    (h : ∀ N, 0 < N → ∀ σ : Fin N → Fin d, mpv A σ = groundSpaceMap B N (C N) σ) :
    IsPhysicalCID A := by
  have hword (i : Fin d) (w : List (Fin d)) : Commute (B i) (Kraus.evalWord B w) := by
    induction w with
    | nil => simp
    | cons j w ih => simpa [Kraus.evalWord] using (hB i j).mul_right ih
  have hcomm (L : ℕ) (O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) :
      Commute (Kraus.mapLM B) (physicalObservableTransfer B L O) := by
    refine LinearMap.ext fun X ↦ ?_
    simp only [mul_apply_eq_comp, physicalObservableTransfer_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Kraus.mapLM_apply, Kraus.map, Finset.mul_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h₁ := (hword i (List.ofFn σ)).eq
    have h₂ := congrArg Matrix.conjTranspose (hword i (List.ofFn τ)).eq
    simp only [Matrix.conjTranspose_mul] at h₂
    calc _ = (B i * Kraus.evalWord B (List.ofFn σ)) * X *
          ((Kraus.evalWord B (List.ofFn τ))ᴴ * (B i)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, h₂]; simp only [Matrix.mul_assoc]
  have hgap {L₁ L₂ : ℕ} (O₁ : Matrix (Fin L₁ → Fin d) (Fin L₁ → Fin d) ℂ)
      (O₂ : Matrix (Fin L₂ → Fin d) (Fin L₂ → Fin d) ℂ) (n₁ n₂ : ℕ) :
      twoRegionTransfer B O₁ O₂ n₁ n₂ = physicalObservableTransfer B L₂ O₂ *
        (physicalObservableTransfer B L₁ O₁ * Kraus.mapLM B ^ (n₂ + n₁)) := by
    rw [twoRegionTransfer, ← mul_assoc (Kraus.mapLM B ^ n₂), ((hcomm L₁ O₁).pow_left n₂).eq,
      pow_add, mul_assoc (physicalObservableTransfer B L₁ O₁)]
  intro L₁ L₂ O₁ O₂ n₁ n₂ m₁ m₂ hL₁ hL₂ hsum
  rw [physicalTwoPointExpectation_eq_trace_closure A B (C (L₂ + n₂ + (L₁ + n₁))) O₁ O₂ n₁ n₂
      (h _ (by omega)),
    physicalTwoPointExpectation_eq_trace_closure A B (C (L₂ + n₂ + (L₁ + n₁))) O₁ O₂ m₁ m₂
      (by rw [show L₂ + n₂ + (L₁ + n₁) = L₂ + m₂ + (L₁ + m₁) by omega]; exact h _ (by omega)),
    hgap, hgap, show n₂ + n₁ = m₂ + m₁ by omega]

end Closure

section Sectors

variable {d r : ℕ} {dim : Fin r → ℕ}

/-- The inclusion of one summand intertwines the direct sum with that summand
(arXiv:1606.00608, eq. `II_CF1`, lines 214--225, at unit weights). -/
theorem directSumTensor_mul_blockInclusion (B : (j : Fin r) → MPSTensor d (dim j)) (j : Fin r)
    (i : Fin d) :
    directSumTensor B i * blockInclusion dim j = blockInclusion dim j * B j i := by
  simpa [← toTensorFromBlocks_one_eq_directSumTensor] using
    toTensorFromBlocks_mul_blockInclusion (fun _ ↦ 1) B j i

/-- The adjoint inclusion of one summand intertwines the direct sum with that summand
(arXiv:1606.00608, eq. `II_CF1`, lines 214--225, at unit weights). -/
theorem blockInclusion_conjTranspose_mul_directSumTensor
    (B : (j : Fin r) → MPSTensor d (dim j)) (j : Fin r) (i : Fin d) :
    (blockInclusion dim j)ᴴ * directSumTensor B i = B j i * (blockInclusion dim j)ᴴ := by
  simpa [← toTensorFromBlocks_one_eq_directSumTensor] using
    blockInclusion_conjTranspose_mul_toTensorFromBlocks (fun _ ↦ 1) B j i

/-- A word of a direct sum is the sum of the included words of its summands
(arXiv:1606.00608, eq. `II_CF1`, lines 214--225, at unit weights). -/
theorem evalWord_directSumTensor_eq_sum (B : (j : Fin r) → MPSTensor d (dim j))
    (w : List (Fin d)) :
    Kraus.evalWord (directSumTensor B) w =
      ∑ j, blockInclusion dim j * Kraus.evalWord (B j) w * (blockInclusion dim j)ᴴ := by
  have h (j : Fin r) : Kraus.evalWord (directSumTensor B) w * blockInclusion dim j =
      blockInclusion dim j * Kraus.evalWord (B j) w :=
    Kraus.evalWord_intertwine _ _ _ (directSumTensor_mul_blockInclusion B j) w
  simp only [← h, Matrix.mul_assoc, ← Finset.mul_sum, sum_blockInclusion_mul_conjTranspose,
    Matrix.mul_one]

/-- Compression to a diagonal sector intertwines powers of the transfer map of a direct sum with
those of the summand (arXiv:1606.00608, lines 1250--1258). -/
theorem blockInclusion_conj_mapLM_pow (B : (j : Fin r) → MPSTensor d (dim j)) (j : Fin r) (n : ℕ)
    (X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ) :
    (blockInclusion dim j)ᴴ * (Kraus.mapLM (directSumTensor B) ^ n) X * blockInclusion dim j =
      (Kraus.mapLM (B j) ^ n) ((blockInclusion dim j)ᴴ * X * blockInclusion dim j) := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
    congr 1
    simp only [Kraus.mapLM_apply, Kraus.map, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := blockInclusion_conjTranspose_mul_directSumTensor B j i
    have h' := congrArg Matrix.conjTranspose h
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h'
    calc _ = ((blockInclusion dim j)ᴴ * directSumTensor B i) * X *
          ((directSumTensor B i)ᴴ * blockInclusion dim j) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, h']; simp only [Matrix.mul_assoc]

/-- The boundary matrix `⨁_j c_j 1` closing the direct sum of the basis tensors to the combination
of their vectors with coefficients `c_j` (arXiv:1606.00608, lines 271--301). -/
noncomputable def sectorClosure (dim : Fin r → ℕ) (c : Fin r → ℂ) :
    Matrix (Fin (∑ j, dim j)) (Fin (∑ j, dim j)) ℂ :=
  ∑ j, c j • (blockInclusion dim j * (blockInclusion dim j)ᴴ)

/-- Closing the direct sum by `⨁_j c_j 1` gives the combination of the vectors of the summands
with coefficients `c_j` (arXiv:1606.00608, lines 271--301). -/
theorem groundSpaceMap_sectorClosure (B : (j : Fin r) → MPSTensor d (dim j)) (c : Fin r → ℂ)
    {N : ℕ} (σ : Fin N → Fin d) :
    groundSpaceMap (directSumTensor B) N (sectorClosure dim c) σ = ∑ j, c j * mpv (B j) σ := by
  simp only [groundSpaceMap_apply, sectorClosure, Finset.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mpv_eq, coeff_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mul_assoc, Kraus.evalWord_intertwine _ _ _ (directSumTensor_mul_blockInclusion B j),
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, blockInclusion_conjTranspose_mul_self,
    Matrix.one_mul]

/-- The sector closure acts on one summand as its coefficient. -/
theorem sectorClosure_mul_blockInclusion (c : Fin r → ℂ) (j : Fin r) :
    sectorClosure dim c * blockInclusion dim j = c j • blockInclusion dim j := by
  rw [sectorClosure, Matrix.sum_mul]
  refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_) (by simp)).trans ?_
  · rw [Matrix.smul_mul, Matrix.mul_assoc, blockInclusion_conjTranspose_mul_eq_zero dim hk,
      Matrix.mul_zero, smul_zero]
  · rw [Matrix.smul_mul, Matrix.mul_assoc, blockInclusion_conjTranspose_mul_self, Matrix.mul_one]

/-- **Realization of sector-supported rank-one insertions.** If the words of length `L` span the
direct sum of the full matrix algebras, the virtual map `X ↦ tr(l X_{jj}) R_{jj}` is the insertion
of an observable on `L` sites.

These are the insertions $|R_j)(l_j|$ and $|r_j)(L_j|$ of arXiv:1606.00608, equations at lines
1250--1258. -/
theorem WordTupleSpanTop.exists_physicalObservableTransfer_rankOne
    {B : (j : Fin r) → MPSTensor d (dim j)} {L : ℕ} (hSpan : WordTupleSpanTop B L) (j : Fin r)
    (R l : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, ∀ X,
      physicalObservableTransfer (directSumTensor B) L O X =
        Matrix.trace (l * ((blockInclusion dim j)ᴴ * X * blockInclusion dim j)) •
          (blockInclusion dim j * R * (blockInclusion dim j)ᴴ) := by
  classical
  set V := blockInclusion dim j with hV
  have hmem (M : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) : V * M * Vᴴ ∈ Submodule.span ℂ
      (Set.range fun σ : Fin L → Fin d ↦ Kraus.evalWord (directSumTensor B) (List.ofFn σ)) := by
    let Φ : ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ]
        Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ :=
      { toFun T := ∑ k, blockInclusion dim k * T k * (blockInclusion dim k)ᴴ
        map_add' := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := by simp [Finset.smul_sum] }
    have hΦ (T) : Φ T = ∑ k, blockInclusion dim k * T k * (blockInclusion dim k)ᴴ := rfl
    have hsingle : Φ (Pi.single j M) = V * M * Vᴴ := by
      rw [hΦ]
      refine (Finset.sum_eq_single j (fun k _ hk ↦ ?_) (by simp)).trans (by rw [Pi.single_eq_same])
      rw [Pi.single_eq_of_ne hk, Matrix.mul_zero, Matrix.zero_mul]
    have hrange : (fun σ : Fin L → Fin d ↦
        Kraus.evalWord (directSumTensor B) (List.ofFn σ)) = Φ ∘ wordTuple B L := by
      funext σ
      simp only [evalWord_directSumTensor_eq_sum, Function.comp_apply, hΦ, wordTuple]
    rw [hrange, Set.range_comp, Submodule.span_image, hSpan, ← hsingle]
    exact Submodule.mem_map_of_mem trivial
  choose O hO using fun b e c ↦ exists_physicalObservableTransfer_mul_of_mem_span
    (directSumTensor B) L _ _ (hmem (R * Matrix.single c b 1)) (hmem (Matrix.single c e 1))
  refine ⟨∑ b, ∑ e, ∑ c, l e b • O b e c, fun X ↦ ?_⟩
  set Y := Vᴴ * X * V with hY
  have hterm (b e c : Fin (dim j)) :
      physicalObservableTransfer (directSumTensor B) L (O b e c) X =
        V * (R * (Y b e • Matrix.single c c 1)) * Vᴴ := by
    rw [hO]
    have hs : Matrix.single c b (1 : ℂ) * Y * Matrix.single e c 1 =
        Y b e • Matrix.single c c 1 := by
      rw [Matrix.single_mul_mul_single]
      simp
    rw [← hs, hY]
    simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, Matrix.mul_assoc]
  rw [← physicalObservableTransferₗ_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    physicalObservableTransferₗ_apply, hterm, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, Matrix.sum_single_one, Matrix.mul_one,
    smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

/-- **Probe of one basis tensor.** At a simultaneous word-spanning length there are two physical
observables whose two-region expectation, on every chain closed by coefficients `c_j`, is
$|c_j|^2\operatorname{tr}(w\,\mathbb E_j^{n_2}(x))\operatorname{tr}(u\,\mathbb E_j^{n_1}(v))$.

This is the calculation of arXiv:1606.00608, lines 1250--1268, for arbitrary virtual matrices in
place of eigenvectors, and for arbitrary weights and multiplicities. -/
theorem WordTupleSpanTop.exists_physicalObservables_trace_closure
    {B : (j : Fin r) → MPSTensor d (dim j)} {L : ℕ} (hSpan : WordTupleSpanTop B L) (j : Fin r)
    (x w u v : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
    ∃ O₁ O₂ : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ, ∀ (n₁ n₂ : ℕ) (c : Fin r → ℂ),
      LinearMap.trace ℂ (Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ)
        (twoRegionTransfer (directSumTensor B) O₁ O₂ n₁ n₂ *
          boundaryConj (sectorClosure dim c)) =
        c j * starRingEnd ℂ (c j) * (Matrix.trace (w * (Kraus.mapLM (B j) ^ n₂) x) *
          Matrix.trace (u * (Kraus.mapLM (B j) ^ n₁) v)) := by
  obtain ⟨O₁, hO₁⟩ := hSpan.exists_physicalObservableTransfer_rankOne j x u
  obtain ⟨O₂, hO₂⟩ := hSpan.exists_physicalObservableTransfer_rankOne j v w
  refine ⟨O₁, O₂, fun n₁ n₂ c ↦ ?_⟩
  set V := blockInclusion dim j
  have hVV : Vᴴ * V = 1 := blockInclusion_conjTranspose_mul_self dim j
  have hincl (Z : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) : Vᴴ * (V * Z * Vᴴ) * V = Z := by
    calc _ = (Vᴴ * V) * Z * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
  have hC : sectorClosure dim c * (V * v * Vᴴ) * (sectorClosure dim c)ᴴ =
      (c j * starRingEnd ℂ (c j)) • (V * v * Vᴴ) := by
    have h := sectorClosure_mul_blockInclusion (dim := dim) c j
    have h' := congrArg Matrix.conjTranspose h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] at h'
    calc _ = (sectorClosure dim c * V) * v * (Vᴴ * (sectorClosure dim c)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h, h']
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def]
          rw [mul_comm]
  let φ : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ →ₗ[ℂ] ℂ :=
    { toFun X := Matrix.trace (w * (Kraus.mapLM (B j) ^ n₂) x) * Matrix.trace (u *
        (Kraus.mapLM (B j) ^ n₁) (Vᴴ * boundaryConj (sectorClosure dim c) X * V))
      map_add' := by simp [Matrix.mul_add, Matrix.add_mul, mul_add]
      map_smul' := by simp [mul_left_comm] }
  have hφ (X) : φ X = Matrix.trace (w * (Kraus.mapLM (B j) ^ n₂) x) * Matrix.trace (u *
      (Kraus.mapLM (B j) ^ n₁) (Vᴴ * boundaryConj (sectorClosure dim c) X * V)) := rfl
  have hmap : twoRegionTransfer (directSumTensor B) O₁ O₂ n₁ n₂ *
      boundaryConj (sectorClosure dim c) = φ.smulRight (V * v * Vᴴ) := by
    refine LinearMap.ext fun X ↦ ?_
    simp only [twoRegionTransfer, mul_apply_eq_comp, hO₁, hO₂, map_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, blockInclusion_conj_mapLM_pow, V,
      LinearMap.smulRight_apply, hφ]
    rw [hincl, smul_eq_mul, mul_comm]
  rw [hmap, LinearMap.trace_smulRight, hφ, boundaryConj_apply, hC, Matrix.mul_smul,
    Matrix.smul_mul, hincl, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

end Sectors

end MPSTensor
