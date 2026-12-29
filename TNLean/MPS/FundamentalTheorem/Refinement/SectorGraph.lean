/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Refinement.Defs
public import TNLean.MPS.FundamentalTheorem.Refinement.SectorChannel
public import TNLean.MPS.FundamentalTheorem.Refinement.StableCorner
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Closure
import QICLean.Kraus.BlockingTransfer
import QICLean.Kraus.Transfer
import TNLean.MPS.FundamentalTheorem.Refinement.RefinableOfDivisible

/-!
# Sparse realizations with arbitrary logical dynamics

Each edge of a directed graph carries one rectangular Kraus operator
between logical systems. The dense channel traces out the source noisy
coordinate and prepares a fixed noisy state at the target. One sparse
channel realizes every power from two onwards, even when the dynamics
on the logical systems exhibit genuine decay.

**Scope restriction (local noisy resets):** This gives the converse of
arXiv:1708.00029, Theorem 4.1, lines 812--818, when the logical Kraus
span of the supplied graph root shrinks no subspace. The general
selection problem in issue #664 remains open.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace MPSTensor.SectorTransport

variable {κ : Type} {m d : κ → ℕ} {D : ℕ} {ε : κ → Type}
  (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
  (w : ∀ i, Fin (m i) → ℝ)
  (s : ∀ i, ε i → κ) (A : ∀ i k, Matrix (Fin (d i)) (Fin (d (s i k))) ℂ)

/-- Kraus operators for a graph of logical transitions with local resets.
The edge `k` ends at `i` and starts at `s i k`. -/
def graphKraus (x : (i : κ) × (k : ε i) × (Fin (m i) × Fin (m (s i k)))) :
    Matrix (Fin D) (Fin D) ℂ :=
  (Real.sqrt (w x.1 x.2.2.1) : ℂ) • (slice W x.1 x.2.2.1 * A x.1 x.2.1 *
    (slice W (s x.1 x.2.1) x.2.2.2)ᴴ)

variable {W w s A} [Fintype κ] [∀ i, Fintype (ε i)]
  {F : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ)}

/-- Trace out the noisy coordinates, apply the logical operations,
and prepare the prescribed noisy states. -/
theorem mapLM_graphKraus (hw : ∀ i a, 0 < w i a)
    (s : ∀ i, ε i → κ) (A : ∀ i k, Matrix (Fin (d i)) (Fin (d (s i k))) ℂ)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (graphKraus W w s A) Y =
      embed W w fun i ↦ ∑ k, A i k * noiseless W Y (s i k) * (A i k)ᴴ := by
  simp only [Kraus.mapLM_apply, Kraus.map_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
    graphKraus, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hw _ _).le, conjTranspose_mul, conjTranspose_conjTranspose,
    embed, assemble, noiseless, read, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
    Matrix.mul_assoc]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- Sparse realization of every power from order two, preserving the
entire embedded logical system. No condition on the logical spectrum
or the number of edges between any two sectors is needed. -/
theorem exists_channel_graph_powers [DecidableEq κ] (hW : W.IsIsometry)
    (hm : ∀ i, 0 < m i) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (s : ∀ i, ε i → κ) (A : ∀ i k, Matrix (Fin (d i)) (Fin (d (s i k))) ℂ)
    (hF : IsChannel F)
    (hact : ∀ Y, F Y = embed W w fun i ↦ ∑ k, A i k * noiseless W Y (s i k) * (A i k)ᴴ) :
    ∃ G : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ),
      IsChannel G ∧ Channel.choiRank G ≤ ∑ i, ∑ k, (m i + m (s i k) - 1) ∧
      (∀ X, G (embed W w X) = F (embed W w X)) ∧ ∀ p : ℕ, 2 ≤ p → G ^ p = F ^ p := by
  obtain ⟨G, hG, hc, hs, hdep, hd, ha⟩ := exists_transitions hW hm hw hw₁ s A
  have he (Y) : read W (G Y) = read W (F Y) := by rw [hact, hd]
  have htp (Y) : (G Y).trace = Y.trace := by
    have h : sectorProj W * F Y = F Y := by rw [hact, embed, sectorProj_mul_assemble hW]
    rw [trace_eq_of_read_eq (hs Y) h (he Y), hF.tp]
  have hGF (X) : G (embed W w X) = F (embed W w X) := by
    rw [ha, hact, noiseless_embed hW hw₁]
  have hmul : G * F = F * F := by
    apply LinearMap.ext
    intro Y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hact Y, hGF]
  refine ⟨G, ⟨hG, htp⟩, hc, hGF, fun p hp ↦ ?_⟩
  induction p, hp using Nat.le_induction with
  | base =>
    rw [pow_two, pow_two, ← hmul]
    exact LinearMap.ext fun Y ↦ hdep _ _ (he Y)
  | succ n hn ih =>
    rw [pow_succ', ih, pow_succ' F, ← Nat.sub_add_cancel (show 1 ≤ n by omega),
      pow_succ' F, ← mul_assoc, hmul, mul_assoc]

end MPSTensor.SectorTransport

/-!
## Choi rank of powers with local noisy resets

Retain one copy of each logical sector. If the Kraus span shrinks
no subspace on this corner, every power retains at least
as many dimensions as the sparse channel needs. For each edge, count
the independent Kraus operators that start or end at the retained copy.
The single operator that does both should be counted just once.
-/

open Matrix Finset Submodule Module

namespace MPSTensor.SectorTransport

variable {κ : Type} {m d : κ → ℕ} {D p : ℕ} {ε : κ → Type} [Fintype κ]
  (W : Matrix (Fin D) ((i : κ) × (Fin (m i) × Fin (d i))) ℂ)
  (z : ∀ i, Fin (m i))

/-- Orthogonal projection onto one copy of each logical sector. -/
def oneCopy : Matrix (Fin D) (Fin D) ℂ :=
  assemble W fun i a ↦ if a = z i then 1 else 0

variable {W z} [DecidableEq κ] {w : ∀ i, Fin (m i) → ℝ}
  {s : ∀ i, ε i → κ} {A : ∀ i k, Matrix (Fin (d i)) (Fin (d (s i k))) ℂ}

private theorem oneCopy_sq (hW : W.IsIsometry) :
    oneCopy W z * oneCopy W z = oneCopy W z := by
  rw [oneCopy, assemble_mul hW]
  congr 1
  funext i a
  split <;> simp

private theorem oneCopy_mul_slice (hW : W.IsIsometry) (i : κ) :
    oneCopy W z * slice W i (z i) = slice W i (z i) := by
  rw [oneCopy, assemble_mul_slice hW, ite_eq_left rfl, Matrix.mul_one]

private theorem slice_mul_oneCopy (hW : W.IsIsometry) (i : κ) :
    (slice W i (z i))ᴴ * oneCopy W z = (slice W i (z i))ᴴ := by
  have he : (oneCopy W z)ᴴ = oneCopy W z := by
    simp only [oneCopy, assemble_conjTranspose, apply_ite Matrix.conjTranspose,
      conjTranspose_one, conjTranspose_zero]
  apply conjTranspose_injective
  rw [conjTranspose_mul, he, conjTranspose_conjTranspose, oneCopy_mul_slice hW]

private def pair {n l : ℕ} (a : Fin n) (b : Fin l) :
    Fin n ⊕ {y : Fin l // y ≠ b} → Fin n × Fin l
  | .inl x => (x, b)
  | .inr y => (a, y.val)

private theorem pair_injective {n l : ℕ} (a : Fin n) (b : Fin l) :
    Function.Injective (pair a b) := by
  rintro (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) he <;>
    simp_all [pair, eq_comm (a := b)]

variable [∀ i, Fintype (ε i)]

/-- If the replicated Kraus operators are independent and their span
shrinks no subspace on one copy of each sector, the linear cost
is a lower bound on the Choi rank of every positive power. -/
theorem cost_le_choiRank_graph_pow (hW : W.IsIsometry)
    (hli : LinearIndependent ℂ (graphKraus W w s A))
    (hn : ∀ U : Submodule ℂ (Fin D → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ)
        (cornerExtension (span ℂ (Set.range (graphKraus W w s A))) (oneCopy W z)) U))
    (hp : 0 < p) :
    ∑ i, ∑ k, (m i + m (s i k) - 1) ≤ Channel.choiRank (Kraus.mapLM (graphKraus W w s A) ^ p) := by
  let ι := (i : κ) × (k : ε i) × (Fin (m i) ⊕ {b : Fin (m (s i k)) // b ≠ z (s i k)})
  let f : ι → (i : κ) × (k : ε i) × (Fin (m i) × Fin (m (s i k))) :=
    Sigma.map id fun i ↦ Sigma.map id fun k ↦ pair (z i) (z (s i k))
  have hi : Function.Injective f :=
    Function.injective_id.sigma_map fun i ↦ Function.injective_id.sigma_map fun _ ↦
      pair_injective _ _
  have hc : Fintype.card ι = ∑ i, ∑ k, (m i + m (s i k) - 1) := by
    simp only [ι, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_subtype_compl (fun b ↦ b = z (s i k))]
    have := (z (s i k)).isLt
    simp
    omega
  rw [← hc, ← Kraus.transferMap_block, Channel.choiRank_mapLM_eq_finrank_span,
    ← Kraus.wordSpan_one, Kraus.wordSpan_block_one, Kraus.wordSpan_eq_pow_one, Kraus.wordSpan_one]
  refine card_le_finrank_pow_of_corner (oneCopy_sq hW) hn (hli.comp f hi)
    (fun i ↦ subset_span ⟨f i, rfl⟩) ?_ hp
  rintro ⟨i, k, a | b⟩
  · right
    simp only [Function.comp_apply, f, Sigma.map, id, pair, graphKraus, Matrix.smul_mul]
    erw [Matrix.mul_assoc, slice_mul_oneCopy hW]
    rfl
  · left
    simp only [Function.comp_apply, f, Sigma.map, id, pair, graphKraus, Matrix.mul_smul]
    erw [← Matrix.mul_assoc, ← Matrix.mul_assoc, oneCopy_mul_slice hW]
    rfl

/-- **Theorem 4.1, converse for a root with noisy resets on a graph.**
The Kraus family of the supplied root may be much larger than the
alphabet of `B`. Only the logical span must shrink no subspace.
The logical channel need not be reversible. -/
theorem isPRefinable_of_graph_root {b : ℕ} (B : MPSTensor b D) (hp : 0 < p)
    (hW : W.IsIsometry) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hF : IsChannel (Kraus.mapLM (graphKraus W w s A)))
    (hpow : Kraus.mapLM B = Kraus.mapLM (graphKraus W w s A) ^ p)
    (hli : LinearIndependent ℂ (graphKraus W w s A))
    (hn : ∀ U : Submodule ℂ (Fin D → ℂ),
      finrank ℂ U ≤ finrank ℂ (Submodule.map₂ (mulVecBilin ℂ ℂ)
        (cornerExtension (span ℂ (Set.range (graphKraus W w s A))) (oneCopy W z)) U)) :
    IsPRefinable B p := by
  by_cases h : p = 1
  · exact h.symm ▸ isPRefinable_one B
  obtain ⟨G, hG, hc, -, he⟩ := exists_channel_graph_powers hW
    (fun i ↦ Nat.zero_lt_of_lt (z i).isLt) hw hw₁ s A hF (mapLM_graphKraus hw s A)
  have hle : Channel.choiRank G ≤ Channel.choiRank (Kraus.mapLM B) := by
    rw [hpow]
    exact hc.trans (cost_le_choiRank_graph_pow hW hli hn hp)
  apply isPRefinable_of_channel_root_hasKrausRankLE B hp G (by rw [he p (by omega), hpow])
  exact ⟨Channel.choiRank G,
    hle.trans (Channel.choiRank_le_of_hasKrausCard ⟨B, fun _ ↦ rfl⟩),
    Channel.hasKrausCard_choiRank_of_cp hG.cp⟩

end MPSTensor.SectorTransport
