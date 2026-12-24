/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Choi.Rectangular
public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
import QICLean.Channel.KrausMap.KrausRank
import QICLean.Channel.PSDConeAutomorphism.CyclicCornerPerturbation
import QICLean.Channel.PSDConeAutomorphism.MeasurementRankReduction
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible

/-!
# Root selection inside a linear family of channel roots

The converse of arXiv:1708.00029, Theorem 4.1, lines 812--818, needs a root
`F` of the transfer map whose Kraus rank is at most the physical dimension
`d`. This module proves that such a root exists whenever the roots supported
in one `r`-dimensional Choi face contain an affine family `F + 𝓗` with

`r ^ 2 < (d + 1) ^ 2 + dim_ℝ 𝓗`.

The mechanism is a dimension count in the positive semidefinite cone
(`Matrix.exists_rank_sq_le_same_measurements` in QICLean): an affine section
contains a matrix whose squared rank is at most the codimension of the section.

**Scope restriction (linear families of roots):** the family `𝓗` is a
hypothesis. The linearized root equation always has at least `r ^ 2 - d ^ 2`
real solutions, but it is not known whether enough of them extend to exact
roots; see `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex`.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-- **Low-rank points of affine sections of the positive cone.** If `𝓗` is a real
space of traceless Hermitian matrices, the affine space `G + 𝓗` through a positive
semidefinite `G` contains a positive semidefinite matrix whose squared rank is at most
the codimension of `𝓗` in the Hermitian matrices. -/
theorem PosSemidef.exists_add_mem_rank_sq_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (𝓗 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hH : ∀ H ∈ 𝓗, H.IsHermitian) (hT : ∀ H ∈ 𝓗, H.trace = 0) :
    ∃ H ∈ 𝓗, (G + H).PosSemidef ∧ (G + H).rank ^ 2 + Module.finrank ℝ 𝓗 ≤ n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 𝓗.zero_mem, by simpa using hG, ?_⟩
    have : Module.finrank ℝ 𝓗 = 0 := Module.finrank_zero_of_subsingleton
    have h := (G + 0).rank_le_width
    simp_all
  -- Measure the class of the Hermitian part modulo `𝓗` and the real scalars.
  let ι := (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)).subtype
  let P := 𝓗.comap ι
  let L := Submodule.span ℝ {(⟨1, isHermitian_one⟩ :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ))}
  have hP : Module.finrank ℝ P = Module.finrank ℝ 𝓗 := by
    rw [(Submodule.equivMapOfInjective ι Subtype.val_injective P).finrank_eq,
      Submodule.map_comap_eq_of_le]
    intro H hh
    exact ⟨⟨H, hH H hh⟩, rfl⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hscalar (c : ℝ) (h : (c • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0) : c = 0 := by
    simpa [trace_smul, hn'] using h
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton fun h => by
    have h1 := congrArg (fun X => (X.val).trace) h
    exact hn' (by simpa using h1)
  have hdisj : P ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨hX, hXL⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hXL
    simp [hscalar c (hT _ hX)]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P L
  have hquot := (P ⊔ L).finrank_quotient_add_finrank
  have hS : Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2 :=
    (finrank_selfAdjoint_matrix (Fin n)).trans (by rw [Fintype.card_fin])
  rw [hdisj, finrank_bot, hP, hL] at hdim
  rw [hS] at hquot
  obtain ⟨B, hB, htr, hF, hrank⟩ := exists_rank_sq_le_same_measurements
    ((P ⊔ L).mkQ ∘ₗ selfAdjointPart ℝ) hG
  obtain ⟨X, hX, Y, hY, hXY⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.eq _).mp hF)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hY
  have hval : X.val + c • 1 = B - G := by
    have h := congrArg Subtype.val hXY
    change X.val + c • 1 = (selfAdjointPart ℝ B : Matrix (Fin n) (Fin n) ℂ) -
      selfAdjointPart ℝ G at h
    rwa [IsSelfAdjoint.coe_selfAdjointPart_apply ℝ hB.isHermitian,
      IsSelfAdjoint.coe_selfAdjointPart_apply ℝ hG.isHermitian] at h
  have hc : c = 0 := hscalar c <| by
    have h := congrArg trace hval
    have hXT : (X.val).trace = 0 := hT _ hX
    rwa [trace_add, hXT, zero_add, trace_sub, htr, sub_self] at h
  have hGB : G + X.val = B := by
    rw [hc, zero_smul, add_zero] at hval
    rw [hval, add_sub_cancel]
  exact ⟨X.val, hX, hGB ▸ hB, by rw [hGB]; omega⟩

end Matrix

namespace MPSTensor

/-- **Root selection in an affine family of roots.** Suppose that `F` is a
completely positive root of the transfer map of `B`, that every member of the
affine family `F + 𝓗` is again a `p`-th root, and that the Choi matrices of `F`
and of the directions in `𝓗` are supported in a common `r`-dimensional face,
those of the directions being Hermitian with trace zero. If
`r ^ 2 < (d + 1) ^ 2 + dim_ℝ 𝓗`, then `B` is `p`-refinable on its original
`d`-letter alphabet. Source context: arXiv:1708.00029, Theorem 4.1, converse,
lines 812--818. -/
theorem isPRefinable_of_affine_root_family
    {d D r p : ℕ} [NeZero D] (B : MPSTensor d D) (hp : 0 < p)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsCPMap F)
    (𝓗 : Submodule ℝ (Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)))
    (hroot : ∀ H ∈ 𝓗, (F + H) ^ p = Kraus.mapLM B)
    (V : Matrix (Fin D × Fin D) (Fin r) ℂ) (hV : Vᴴ * V = 1)
    (hFV : ∃ G, ChoiRectangular.choiMatrix F = V * G * Vᴴ)
    (hHV : ∀ H ∈ 𝓗, ∃ J : Matrix (Fin r) (Fin r) ℂ, J.IsHermitian ∧ J.trace = 0 ∧
      ChoiRectangular.choiMatrix H = V * J * Vᴴ)
    (hdim : r ^ 2 < (d + 1) ^ 2 + Module.finrank ℝ 𝓗) :
    IsPRefinable B p := by
  have hrec (X : Matrix (Fin r) (Fin r) ℂ) : Vᴴ * (V * X * Vᴴ) * V = X := by
    calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨G, hG⟩ := hFV
  -- Face coordinates of a direction, as a real-linear map.
  let ψ : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun H => Vᴴ * ChoiRectangular.choiMatrix H * V
      map_add' := fun H K => by
        rw [ChoiRectangular.choiMatrix_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c H => by
        rw [← Complex.coe_smul, ChoiRectangular.choiMatrix_smul]
        simp }
  have hψ : ∀ H ∈ 𝓗, (ψ H).IsHermitian ∧ (ψ H).trace = 0 ∧
      ChoiRectangular.choiMatrix H = V * ψ H * Vᴴ := by
    intro H hH
    obtain ⟨J, hJ, hJT, hHJ⟩ := hHV H hH
    have : ψ H = J := by
      change Vᴴ * ChoiRectangular.choiMatrix H * V = J
      rw [hHJ, hrec]
    rw [this]
    exact ⟨hJ, hJT, hHJ⟩
  have hinj : Set.InjOn ψ 𝓗 := by
    intro H hH K hK h
    apply ChoiRectangular.choiMatrix_injective
    rw [(hψ H hH).2.2, (hψ K hK).2.2, h]
  have hfin : Module.finrank ℝ (𝓗.map ψ) = Module.finrank ℝ 𝓗 := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj fun H K h =>
      Subtype.ext (hinj H.property K.property h)
  have hGpos : G.PosSemidef := by
    have h := (ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef F).mp hF
    simpa only [hG, hrec] using h.conjTranspose_mul_mul_same V
  obtain ⟨_, ⟨H, hH, rfl⟩, hpos, hsq⟩ := hGpos.exists_add_mem_rank_sq_le
    (𝓗.map ψ) (by rintro _ ⟨H, hH, rfl⟩; exact (hψ H hH).1)
    (by rintro _ ⟨H, hH, rfl⟩; exact (hψ H hH).2.1)
  have hrank : (G + ψ H).rank ≤ d := by
    rw [hfin] at hsq
    have h : (G + ψ H).rank ^ 2 < (d + 1) ^ 2 := by omega
    exact Nat.lt_succ_iff.mp (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h)
  have hChoi : ChoiRectangular.choiMatrix (F + H) = V * (G + ψ H) * Vᴴ := by
    rw [ChoiRectangular.choiMatrix_add, hG, (hψ H hH).2.2, Matrix.mul_add, Matrix.add_mul]
  have hCP : IsCPMap (F + H) := by
    rw [ChoiRectangular.isCPMap_iff_choiMatrix_posSemidef, hChoi]
    exact hpos.mul_mul_conjTranspose_same V
  have hle : Channel.choiRank (F + H) ≤ d := by
    change (ChoiRectangular.choiMatrix (F + H)).rank ≤ d
    rw [hChoi]
    exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrank
  exact isPRefinable_of_channel_root_hasKrausRankLE B hp (F + H) (hroot H hH).symm
    ⟨_, hle, Channel.hasKrausCard_choiRank_of_cp hCP⟩

/-- **Root selection along null directions.** The affine-family criterion for
a real space `𝓗` of square-zero directions anticommuting with the root `F` and
killed by `F ^ 2`; annihilating directions, with `F * H = H * F = 0`, are the
main special case. Source context: arXiv:1708.00029, Theorem 4.1, converse,
lines 812--818. -/
theorem isPRefinable_of_null_family
    {d D r p : ℕ} [NeZero D] (B : MPSTensor d D) (hp : 2 ≤ p)
    {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)} (hF : IsCPMap F)
    (hpow : Kraus.mapLM B = F ^ p)
    (𝓗 : Submodule ℝ (Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)))
    (hmixed : ∀ H ∈ 𝓗, F * H + H * F = 0) (hsq : ∀ H ∈ 𝓗, H * H = 0)
    (hkill : ∀ H ∈ 𝓗, F ^ 2 * H = 0)
    (V : Matrix (Fin D × Fin D) (Fin r) ℂ) (hV : Vᴴ * V = 1)
    (hFV : ∃ G, ChoiRectangular.choiMatrix F = V * G * Vᴴ)
    (hHV : ∀ H ∈ 𝓗, ∃ J : Matrix (Fin r) (Fin r) ℂ, J.IsHermitian ∧ J.trace = 0 ∧
      ChoiRectangular.choiMatrix H = V * J * Vᴴ)
    (hdim : r ^ 2 < (d + 1) ^ 2 + Module.finrank ℝ 𝓗) :
    IsPRefinable B p :=
  isPRefinable_of_affine_root_family B (by omega) hF 𝓗
    (fun H hH => (add_pow_eq_of_anticommuting_square_zero (hmixed H hH) (hsq H hH)
      (hkill H hH) hp).trans hpow.symm) V hV hFV hHV hdim

end MPSTensor
