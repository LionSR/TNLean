/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PreBialgebraDual.PreBialgebraDualAntipode

/-!
# The pair-groupoid fusion family

We construct the parameterized `r = 1`, `d = 4`, `bondDim 0 = 2` fusion family
`pairGroupoidFamily U V` with conjugated matrix-unit letters `U * E_{ab} * V` (`U * V = V * U = 1`),
its counit `pairGroupoidCounit`, and the boundary star `pairGroupoidStar` induced by the gauge
`G = conj U * V`, `H = U * conj V`. At `U = V = 1` the family is the unit block of
`MixedActiveMultiplicityFusionData` at `D₀ = D₁ = 1`. The matrix units, the fusion isometry,
and the block lift of the model are `PairGroupoid.unit`, `PairGroupoid.embed`, and
`PairGroupoid.lift`. The weak-Hopf structure at `U = V = 1` and the sharpness counterexamples
at non-unitary and non-isometric gauges are in `PreBialgebraDualPairGroupoid`.

## References

* Molnár et al., arXiv:2204.05940v1, Section 4 and Section 6.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5 and Appendix B, lines 2463--2466.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker

noncomputable section

namespace MPOTensor

namespace CompleteZipperFusionFamily

namespace PairGroupoid

/-- The matrix-unit position `(i / 2, i % 2)` of the letter index `i : Fin 4` of the
pair-groupoid model. -/
def pair (i : Fin 4) : Fin 2 × Fin 2 :=
  (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)

private def pgIdx (ab : Fin 2 × Fin 2) : Fin 4 := ⟨2 * ab.1.val + ab.2.val, by omega⟩

/-- Unconjugated letters of the pair-groupoid model: the matrix unit `E_{ab}` with
`(a, b) = pair i` on a diagonal index pair `(i, i)`, and zero off the diagonal. -/
def unit (ik : Fin 4 × Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if ik.1 = ik.2 then Matrix.single (pair ik.1).1 (pair ik.1).2 1 else 0

/-- Fusion isometry of the pair-groupoid model, embedding the single fused bond
`Σ (_ : Fin 1), Fin 1 × Fin 2` onto the diagonal `{(a, a)}` of the product bond
`Fin 2 × Fin 2`. -/
def embed : Matrix (Fin 2 × Fin 2) ((_ : Fin 1) × (Fin 1 × Fin 2)) ℂ :=
  fun ab s ↦ if ab.1 = s.2.2 ∧ ab.2 = s.2.2 then 1 else 0

/-- A `2 × 2` matrix `M` acting on the single fused bond block of the pair-groupoid model
as `1 ⊗ M`. -/
def lift (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((_ : Fin 1) × (Fin 1 × Fin 2)) ((_ : Fin 1) × (Fin 1 × Fin 2)) ℂ :=
  Matrix.blockDiagonal' fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ M

/-- The block lift of the pair-groupoid model is multiplicative. -/
theorem lift_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    lift (M * N) = lift M * lift N := by
  simp only [lift, ← Matrix.blockDiagonal'_mul]
  congr 1; funext _; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The block lift of the pair-groupoid model is unital. -/
theorem lift_one : lift 1 = 1 := by
  simp only [lift, ← Matrix.blockDiagonal'_one]; congr 1; funext _; simp

/-- The matrix `W` carried to the diagonal `{(a, a)}` of the product bond by the fusion
isometry has entry `W a c` at `((a, a), (c, c))` and vanishes elsewhere. -/
theorem embed_mul_lift_mul_conjTranspose_apply (W : Matrix (Fin 2) (Fin 2) ℂ) (a b c e : Fin 2) :
    (embed * lift W * embedᴴ) (a, b) (c, e) = if a = b ∧ c = e then W a c else 0 := by
  simp only [Matrix.mul_apply, embed, lift, Matrix.blockDiagonal'_apply,
    Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply, Matrix.kroneckerMap_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp [Fin.sum_univ_two]

end PairGroupoid

section PairGroupoidModel

open PairGroupoid

private theorem pgConj_WV {U V : Matrix (Fin 2) (Fin 2) ℂ} (hUV : U * V = 1) (hVU : V * U = 1) :
    (lift U * embedᴴ * (V ⊗ₖ V)) * ((U ⊗ₖ U) * embed * lift V) = 1 := by
  have h0 : embedᴴ * embed = 1 := by
    ext ⟨c, μ, x⟩ ⟨c', μ', y⟩
    fin_cases c; fin_cases c'; fin_cases μ; fin_cases μ'; fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, embed, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  calc (lift U * embedᴴ * (V ⊗ₖ V)) * ((U ⊗ₖ U) * embed * lift V)
      = lift U * embedᴴ * ((V ⊗ₖ V) * (U ⊗ₖ U)) * embed * lift V := by
        simp [Matrix.mul_assoc]
    _ = lift U * (embedᴴ * embed) * lift V := by
        rw [← Matrix.mul_kronecker_mul, hVU, Matrix.one_kronecker_one, Matrix.mul_one]
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [h0, Matrix.mul_one, ← lift_mul, hUV, lift_one]

private theorem pgConj_rec {U V : Matrix (Fin 2) (Fin 2) ℂ} (hVU : V * U = 1) (i k : Fin 4) :
    (∑ j : Fin 4, (U * unit (i, j) * V) ⊗ₖ (U * unit (j, k) * V)) =
      ((U ⊗ₖ U) * embed * lift V) * lift (U * unit (i, k) * V) *
        (lift U * embedᴴ * (V ⊗ₖ V)) := by
  have hbase : (∑ j : Fin 4, unit (i, j) ⊗ₖ unit (j, k)) =
      embed * lift (unit (i, k)) * embedᴴ := by
    by_cases hik : i = k
    · subst hik; rw [Finset.sum_eq_single i]
      · ext ⟨a, b⟩ ⟨c, e⟩
        rw [embed_mul_lift_mul_conjTranspose_apply, Matrix.kroneckerMap_apply]
        simp only [unit, ↓reduceIte, Matrix.single_apply]
        rw [← ite_and, ite_zero_mul_ite_zero, mul_one]
        refine if_congr ⟨?_, ?_⟩ rfl rfl
        · rintro ⟨⟨ha, hc⟩, hb, he⟩
          exact ⟨⟨ha.symm.trans hb, hc.symm.trans he⟩, ha, hc⟩
        · rintro ⟨⟨hab, hce⟩, ha, hc⟩
          exact ⟨⟨ha, hc⟩, ha.trans hab, hc.trans hce⟩
      · intro j _ hji; simp [unit, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hl : ∑ j : Fin 4, unit (i, j) ⊗ₖ unit (j, k) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; simp [unit, hik]
          · simp [unit, hij]
      have hr : lift (unit (i, k)) = 0 := by
        ext ⟨c, μ, x⟩ ⟨c', μ', y⟩; simp [unit, hik, lift, Matrix.blockDiagonal'_apply]
      rw [hl, hr, Matrix.mul_zero, Matrix.zero_mul]
  have hlhs : (∑ j : Fin 4, (U * unit (i, j) * V) ⊗ₖ (U * unit (j, k) * V)) =
      (U ⊗ₖ U) * (∑ j : Fin 4, unit (i, j) ⊗ₖ unit (j, k)) * (V ⊗ₖ V) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  rw [hlhs, hbase]
  calc (U ⊗ₖ U) * (embed * lift (unit (i, k)) * embedᴴ) * (V ⊗ₖ V)
      = (U ⊗ₖ U) * embed * lift (V * U * unit (i, k) * (V * U)) * embedᴴ * (V ⊗ₖ V) := by
        rw [hVU, Matrix.one_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [lift_mul, Matrix.mul_assoc]

/-- Parameterized conjugated pair-groupoid fusion family (`r = 1`, `d = 4`, `bondDim 0 = 2`)
with letters `U * E_{ab} * V`. At `U = V = 1` this is the unit block of
`MixedActiveMultiplicityFusionData` for `D₀ = D₁ = 1`. -/
def pairGroupoidFamily (U V : Matrix (Fin 2) (Fin 2) ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    CompleteZipperFusionFamily (Fin 1) (Fin 4) where
  bondDim _ := 2
  bondDim_pos _ := by decide
  tensor _ ik := U * unit ik * V
  tensor_injective _ := by
    change Submodule.span ℂ _ = ⊤; refine top_unique fun M _ ↦ ?_
    let N := V * M * U
    have hM : M = ∑ a : Fin 2, ∑ b : Fin 2,
        N a b • (U * unit (pgIdx (a, b), pgIdx (a, b)) * V) := by
      have hN : N = ∑ a : Fin 2, ∑ b : Fin 2, N a b • Matrix.single a b (1 : ℂ) := by
        ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.sum_apply, Matrix.single_apply]
      calc M = U * N * V := by
            simp only [N, Matrix.mul_assoc, hUV, Matrix.mul_one]
            rw [← Matrix.mul_assoc U V, hUV, Matrix.one_mul]
        _ = ∑ a : Fin 2, ∑ b : Fin 2, N a b • (U * Matrix.single a b 1 * V) := by
            conv_lhs => rw [hN]
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            fin_cases a <;> fin_cases b <;> simp [unit, pair, pgIdx]
    rw [hM]; exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(pgIdx (a, b), pgIdx (a, b)), rfl⟩)
  fusionMultiplicity _ _ _ := 1
  fusionSynthesis _ _ := (U ⊗ₖ U) * embed * lift V
  fusionAnalysis _ _ := lift U * embedᴴ * (V ⊗ₖ V)
  analysis_mul_synthesis _ _ := by exact pgConj_WV hUV hVU
  pairLetter_eq_synthesis_mul_directSum_mul_analysis _ _ i k := by exact pgConj_rec hVU i k
  pairLetter_mul_synthesis _ _ i k := by
    rw [pgConj_rec hVU i k, Matrix.mul_assoc, pgConj_WV hUV hVU, Matrix.mul_one]; rfl
  analysis_mul_pairLetter _ _ i k := by
    change (lift U * embedᴴ * (V ⊗ₖ V)) *
        (∑ j : Fin 4, (U * unit (i, j) * V) ⊗ₖ (U * unit (j, k) * V)) =
      lift (U * unit (i, k) * V) * (lift U * embedᴴ * (V ⊗ₖ V))
    rw [pgConj_rec hVU i k]
    calc (lift U * embedᴴ * (V ⊗ₖ V)) *
          (((U ⊗ₖ U) * embed * lift V) * lift (U * unit (i, k) * V) *
            (lift U * embedᴴ * (V ⊗ₖ V)))
        = ((lift U * embedᴴ * (V ⊗ₖ V)) * ((U ⊗ₖ U) * embed * lift V)) *
            lift (U * unit (i, k) * V) * (lift U * embedᴴ * (V ⊗ₖ V)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [pgConj_WV hUV hVU, Matrix.one_mul]
  blockLeftInverse s ik :=
    if ik.1 = ik.2 then V (pair ik.1).1 s.2.1 * U s.2.2 (pair ik.1).2 else 0
  blockLeftInverse_apply c d x y x' y' := by
    fin_cases c; fin_cases d; simp only [↓reduceDIte]
    have hsum : (∑ i : Fin 4, ∑ k : Fin 4,
        (if i = k then V (pair i).1 x * U y (pair i).2 else 0) *
          (U * unit (i, k) * V) x' y') = (U * V) x' x * (U * V) y y' := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp [unit, pair, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four,
        Fin.sum_univ_two]; ring
    rw [hsum, hUV, Matrix.one_apply, Matrix.one_apply]
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;> simp

/-- Counit on `pairGroupoidFamily U V` given by `X ↦ ∑_{a,b} (V * X 0 * U) a b`. -/
def pairGroupoidCounit (U V : Matrix (Fin 2) (Fin 2) ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    (pairGroupoidFamily U V hUV hVU).BoundarySpace →ₗ[ℂ] ℂ :=
  (pairGroupoidFamily U V hUV hVU).tracePairing fun _ ↦ U * Matrix.of (fun _ _ ↦ (1 : ℂ)) * V

theorem pairGroupoidCounit_letter (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1) (i k : Fin 4) :
    pairGroupoidCounit U V hUV hVU ((pairGroupoidFamily U V hUV hVU).letter i k) =
      if i = k then 1 else 0 := by
  rw [pairGroupoidCounit, tracePairing_apply, Finset.univ_unique, Finset.sum_singleton]
  change (U * Matrix.of (fun _ _ ↦ (1 : ℂ)) * V * (U * unit (i, k) * V)).trace = _
  have hmul : U * Matrix.of (fun _ _ ↦ (1 : ℂ)) * V * (U * unit (i, k) * V) =
      U * (Matrix.of (fun _ _ ↦ (1 : ℂ)) * unit (i, k)) * V := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
  by_cases hik : i = k
  · subst hik; fin_cases i <;>
      (simp only [unit, pair, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.single_apply, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte]
       norm_num)
  · simp [unit, hik]

/-- Boundary star involution on `pairGroupoidFamily U V` induced by `G = U.map conj * V` and
`H = U * V.map conj`. -/
def pairGroupoidStar (U V : Matrix (Fin 2) (Fin 2) ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    PreBialgebraBoundaryStar ((pairGroupoidFamily U V hUV hVU).BoundaryPreBialgebra
      (pairGroupoidCounit U V hUV hVU) (pairGroupoidCounit_letter U V hUV hVU)) :=
  (pairGroupoidFamily U V hUV hVU).boundaryStarOfGauge
    (pairGroupoidCounit U V hUV hVU) (pairGroupoidCounit_letter U V hUV hVU)
    id (fun _ ↦ U.map (starRingEnd ℂ) * V) (fun _ ↦ U * V.map (starRingEnd ℂ))
    (fun _ ↦ by
      calc (U * V.map (starRingEnd ℂ)) * (U.map (starRingEnd ℂ) * V)
          = U * ((V * U).map (starRingEnd ℂ)) * V := by
            simp only [Matrix.map_mul, Matrix.mul_assoc]
        _ = 1 := by
          rw [hVU, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.mul_one, hUV])
    (fun _ i k ↦ by
      have hbase : (unit (k, i)).map (starRingEnd ℂ) = unit (i, k) := by
        ext a b; by_cases hik : i = k
        · subst hik; simp [unit, Matrix.single_apply]
        · simp [unit, hik, Ne.symm hik]
      change (U * unit (k, i) * V).map (starRingEnd ℂ) =
        (U.map (starRingEnd ℂ) * V) * (U * unit (i, k) * V) * (U * V.map (starRingEnd ℂ))
      rw [Matrix.map_mul, Matrix.map_mul, hbase]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul, ← Matrix.mul_assoc V U, hVU,
        Matrix.one_mul])

/-- The boundary star of the pair-groupoid model reverses letters: `⋆ E_{ik} = E_{ki}`. -/
theorem pairGroupoidStar_letter (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1) (i k : Fin 4) :
    (pairGroupoidStar U V hUV hVU).equiv (BoundaryPreBialgebra.letter i k) =
      BoundaryPreBialgebra.letter k i :=
  (pairGroupoidFamily U V hUV hVU).boundaryStarOfGauge_letter _ _ _ _ _ _ _ i k

/-- For a unitary bond gauge (`U * conj V = (conj U * V)ᴴ`), the boundary star of the
pair-groupoid model commutes with the entrywise conjugate transposition of boundary
elements. -/
theorem pairGroupoidStar_comm_conjTranspose (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hUnit : U * V.map (starRingEnd ℂ) = (U.map (starRingEnd ℂ) * V)ᴴ)
    (X : (pairGroupoidFamily U V hUV hVU).BoundaryPreBialgebra
      (pairGroupoidCounit U V hUV hVU) (pairGroupoidCounit_letter U V hUV hVU)) :
    (pairGroupoidFamily U V hUV hVU).boundaryConjTranspose
        ((pairGroupoidStar U V hUV hVU).equiv X) =
      (pairGroupoidStar U V hUV hVU).equiv
        ((pairGroupoidFamily U V hUV hVU).boundaryConjTranspose X) :=
  (pairGroupoidFamily U V hUV hVU).boundaryStarOfGauge_comm_conjTranspose_of_unitary
    id _ _ _ _ (fun _ ↦ hUnit) X

end PairGroupoidModel

end CompleteZipperFusionFamily

end MPOTensor
