/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.OrthogonalInputRank
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorDynamics
import QICLean.Channel.KrausMap.CompletelyPositiveClosure
import QICLean.Channel.KrausMap.KrausMap

/-!
# Logical instrument on transient inputs

On the transient corner of dimension \(t\), the projected first step prepares
one logical output per sector, with a fixed noisy state. The Choi rank of
each such operation is bounded by the cost on the transient input corner
at *every* positive time. This follows by filtering the corresponding
future output once, with no rank cost.
-/

@[expose] public section

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m d : κ → ℕ} {D t : ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ} {J : Matrix (Fin D) (Fin t) ℂ}
  {π : Equiv.Perm κ} {U : ∀ i, Matrix (Fin (d i)) (Fin (d (π i))) ℂ}
  {P F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

omit [DecidableEq κ] in
/-- The sum of the slice projections projects onto the entire image. -/
theorem sectorProj_eq_mul_adjoint : sectorProj W = W * Wᴴ := by
  ext a b
  simp only [sectorProj, assemble, Matrix.mul_one, Matrix.sum_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type, slice, submatrix_apply, id_eq]

/-- Coordinates on the orthogonal complement of the recurrent support. -/
theorem exists_transient_coordinates (hW : W.IsIsometry) :
    ∃ t, (∑ i, m i * d i) + t = D ∧
      ∃ J : Matrix (Fin D) (Fin t) ℂ, Jᴴ * J = 1 ∧ J * Jᴴ = 1 - sectorProj W := by
  have hc := hW.card_le W
  rw [Fintype.card_fin] at hc
  obtain ⟨J, hj, -, hs⟩ := exists_orthogonal_complement hW (Nat.add_sub_of_le hc)
  refine ⟨_, ?_, J, hj, ?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using
      Nat.add_sub_of_le hc
  · rw [sectorProj_eq_mul_adjoint]
    exact eq_sub_of_add_eq (by rwa [add_comm])

/-- A rectangular operation for each logical output on transient inputs.
Each can be extracted from any positive time by two single matrix filters. -/
theorem exists_logical_instrument (hF : IsChannel F) (hP : IsChannel P)
    (hW : W.IsIsometry) (hm : ∀ i, 0 < m i) (hw : ∀ i a, 0 < w i a)
    (hj : Jᴴ * J = 1) (hq : J * Jᴴ = 1 - sectorProj W)
    (hran : ∀ Y, ∃ X, P Y = embed W w X) (hU : ∀ i, (U i).IsUnitaryBetween)
    (hact : ∀ X, F (embed W w X) = embed W w fun i ↦ U i * X (π i) * (U i)ᴴ) :
    ∃ B : ∀ i, Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ,
      (∀ i, IsCPMap (B i)) ∧ (∀ Y, F (P (J * Y * Jᴴ)) = embed W w fun i ↦ B i Y) ∧
      ∀ i n, 0 < n → Channel.choiRank (B i) ≤
        Channel.choiRank (F ^ n * P * singleKrausMap (1 - sectorProj W)) := by
  have hfuture (Y) : ∃ X, F (P Y) = embed W w X := by
    obtain ⟨X, hX⟩ := hran Y
    exact ⟨_, by rw [hX, hact]⟩
  choose L hl using exists_sector_filter hW hm hw π.bijective hU hact 0
  let B (i) := (singleKrausMap (L i)).comp ((F * P).comp (singleKrausMap J))
  have he (Y) : F (P (J * Y * Jᴴ)) = embed W w fun i ↦ B i Y := by
    obtain ⟨X, hX⟩ := hfuture (J * Y * Jᴴ)
    rw [hX]
    congr 1
    funext i
    simp only [B, LinearMap.comp_apply, singleKrausMap_apply, mul_apply_eq_comp, hX]
    simpa using (hl i X).symm
  refine ⟨B, fun i ↦ (singleKrausMap_isCPMap _).comp
    ((hF.cp.comp hP.cp).comp (singleKrausMap_isCPMap J)), he, ?_⟩
  rintro i (_ | n) hn
  · omega
  obtain ⟨V, hv⟩ := exists_sector_filter hW hm hw π.bijective hU hact n i
  let T := F ^ (n + 1) * P * singleKrausMap (1 - sectorProj W)
  have ht : IsCPMap T := ((hF.cp.pow _).comp hP.cp).comp (singleKrausMap_isCPMap _)
  have heq : B i = (singleKrausMap V).comp (T.comp (singleKrausMap J)) := by
    apply LinearMap.ext
    intro Y
    have hj' : singleKrausMap (1 - sectorProj W) (singleKrausMap J Y) = J * Y * Jᴴ := by
      rw [← hq, singleKrausMap_apply, singleKrausMap_apply, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc J Jᴴ, ← Matrix.mul_assoc Jᴴ,
        ← Matrix.mul_assoc Jᴴ, hj, Matrix.one_mul, ← Matrix.mul_assoc J Y Jᴴ,
        Matrix.mul_assoc _ Jᴴ, ← Matrix.mul_assoc Jᴴ, hj, Matrix.one_mul]
    unfold T
    symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_apply_eq_comp, hj',
      mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, he, singleKrausMap_apply, hv]
  exact heq.symm ▸ choiRank_sandwich_le ht V J

end MPSTensor.SectorTransport

/-!
## Sharing a single set of Kraus labels between different output sectors

Align the Kraus operators of the logical instrument in different sectors,
padding each list to the largest length. The sum with the same label across
sectors creates coherences. The next step measures the sector and the noisy
basis, so it is insensitive to all those coherences. Only the largest
logical Choi rank is charged to the transient input.
-/

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m d : κ → ℕ} {D t : ℕ}
  {W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ}
  {w : ∀ i, Fin (m i) → ℝ} {J : Matrix (Fin D) (Fin t) ℂ}

/-- Each transient output can use the same list of Kraus labels. The
longest individual list suffices for matching all measured outputs. -/
theorem exists_shared_output (hW : W.IsIsometry) (hw : ∀ i a, 0 < w i a)
    {B : ∀ i, Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hB : ∀ i, IsCPMap (B i)) {r : ℕ} (hr : ∀ i, Channel.choiRank (B i) ≤ r) :
    ∃ H : Matrix (Fin t) (Fin t) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ, IsCPMap H ∧
      Channel.choiRank H ≤ r ∧ (∀ Y, sectorProj W * H Y = H Y) ∧
      ∀ Y, read W (H Y) = read W (embed W w fun i ↦ B i Y) := by
  choose C hc using fun i ↦ Channel.hasKrausCard_mono
    (Channel.hasKrausCard_choiRank_of_cp (hB i)) (hr i)
  let K (k : Fin r) := ∑ i, ∑ a, (Real.sqrt (w i a) : ℂ) • (slice W i a * C i k)
  have hs (k) : sectorProj W * K k = K k := by
    simp only [K, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, sectorProj_mul_slice hW]
  have hslice (i a k) :
      (slice W i a)ᴴ * K k = (Real.sqrt (w i a) : ℂ) • C i k := by
    have h : (slice W i a)ᴴ * slice W i a = 1 := slice_isIsometry hW i a
    simp only [K, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc]
    rw [sum_eq_single i, sum_eq_single a]
    · rw [h, Matrix.one_mul]
    · intro b _ hb
      rw [slice_orthogonal_of_ne hW (Ne.symm hb), Matrix.zero_mul, smul_zero]
    · simp
    · intro j _ hj
      exact sum_eq_zero fun _ _ ↦ by
        rw [slice_orthogonal hW (Ne.symm hj), Matrix.zero_mul, smul_zero]
    · simp
  refine ⟨Kraus.mapLM K, Kraus.isCPMap_mapLM _,
    Channel.choiRank_le_of_hasKrausCard ⟨K, fun _ ↦ rfl⟩, fun Y ↦ ?_, fun Y ↦ ?_⟩
  · simp only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_sum, ← Matrix.mul_assoc, hs]
  · funext i a
    rw [embed, read_assemble hW, hc i, Finset.smul_sum, read,
      Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (K k)ᴴ,
      ← conjTranspose_conjTranspose (slice W i a), ← conjTranspose_mul,
      conjTranspose_conjTranspose, hslice]
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i a).le]

end MPSTensor.SectorTransport
