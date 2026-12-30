/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.DisjointSum
public import TNLean.MPS.ParentHamiltonian.Gap.Locality.SpectralCut
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# When one side of a cut cannot affect the low-energy sector

For independent regions with energies `a` and `b` the cutoff condition
`a + b ≤ E` can be independent of the first region. This property is
invariant under changes of either Hamiltonian that keep their sum in a
one-sided perturbation window narrower than the spectral gap. We track
the actual ordered energy pairs, not only the rank of the projection.

These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {A B H K : Matrix m m ℂ}
  {E δ w : ℝ}

/-- At fixed energy of the second subsystem every level of the first
is included or every level is excluded. -/
def CutInsensitive (A B : Matrix m m ℂ) (E : ℝ) : Prop :=
  ∀ a ∈ spectrum ℝ A, ∀ b ∈ spectrum ℝ B, a + b ≤ E →
    ∀ a' ∈ spectrum ℝ A, a' + b ≤ E

theorem cutInsensitive_iff (ha : A.IsHermitian) (hb : B.IsHermitian) :
    CutInsensitive A B E ↔
      ∀ i j, ha.eigenvalues i + hb.eigenvalues j ≤ E →
        ∀ i', ha.eigenvalues i' + hb.eigenvalues j ≤ E := by
  simp only [CutInsensitive, ha.spectrum_real_eq_range_eigenvalues,
    hb.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

theorem cutInsensitive_zero [Nonempty m] (B : Matrix m m ℂ) (E : ℝ) :
    CutInsensitive 0 B E := by
  simp [CutInsensitive, spectrum.zero_eq]

theorem IsHermitian.SpectralCut.not_cutInsensitive_zero [Nonempty m]
    {hH : H.IsHermitian} (h : hH.SpectralCut E δ) : ¬CutInsensitive H 0 E := by
  obtain ⟨i, hi⟩ := h.below
  obtain ⟨j, hj⟩ := h.above
  intro hh
  rw [CutInsensitive, spectrum.zero_eq, hH.spectrum_real_eq_range_eigenvalues] at hh
  exact hj.not_ge (by simpa using hh _ ⟨i, rfl⟩ 0 rfl (by simpa) _ ⟨j, rfl⟩)

/-- A perturbation directed downwards preserves an explicit forbidden interval. -/
theorem IsHermitian.SpectralCut.le_or_ge {hH : H.IsHermitian}
    (h : hH.SpectralCut E δ) (hk : K.IsHermitian) (h₀ : K ≤ H)
    (h₁ : H ≤ K + w • 1) {x : ℝ} (hx : x ∈ spectrum ℝ K) :
    x ≤ E ∨ E + δ - w ≤ x := by
  obtain ⟨i, rfl⟩ := hk.spectrum_real_eq_range_eigenvalues ▸ hx
  rcases le_or_gt (hk.eigenvalues i) E with he | he
  · exact Or.inl he
  · exact Or.inr (sub_le_iff_le_add.mpr ((h.separated i
      (he.trans_le (hk.eigenvalues_mono hH h₀ i))).trans (hH.eigenvalues_le_add hk h₁ i)))

/-- A continuous curve of spectral values in the perturbation window
cannot cross the gap. -/
theorem IsHermitian.SpectralCut.le_of_continuous {hH : H.IsHermitian}
    (h : hH.SpectralCut E δ) (hw : w < δ) {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ K : Matrix m m ℂ, K.IsHermitian ∧
      K ≤ H ∧ H ≤ K + w • 1 ∧ f t ∈ spectrum ℝ K)
    (h₀ : f 0 ≤ E) : f 1 ≤ E := by
  by_contra! h₁
  obtain ⟨K, hk, hle, hge, hm⟩ := hs 1 ⟨zero_le_one, le_rfl⟩
  have hend := (h.le_or_ge hk hle hge hm).resolve_left h₁.not_ge
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show E + (δ - w) / 2 ∈ Set.Icc (f 0) (f 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨K', hk', hl', hg', hm'⟩ := hs t ht
  rcases h.le_or_ge hk' hl' hg' hm' with he | he <;> linarith

private theorem eigenvalues_line (ha : A.IsHermitian) (hb : B.IsHermitian) (i : m) :
    let M := fun t : ℝ ↦ (1 - t) • A + t • B
    let hM : ∀ t, (M t).IsHermitian := fun _ ↦
      (ha.smul (IsSelfAdjoint.all _)).add (hb.smul (IsSelfAdjoint.all _))
    Continuous (fun t ↦ (hM t).eigenvalues i) := by
  intro M hM
  have hc : Continuous M := by unfold M; fun_prop
  rw [continuous_iff_continuousAt]
  intro t
  exact IsHermitian.eigenvalues₀_tendsto hM (hM t) (hc.continuousAt (x := t)) _

end Matrix

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S : Finset V}
  {A B C F H : Matrix (Config X) (Config X) ℂ} {E δ w : ℝ}

private theorem ordered_pair_le (hH : H.IsHermitian) (h : hH.SpectralCut E δ) (hw : w < δ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hf : F.IsHermitian)
    (hmA : A ∈ supportedOperators X D) (hmB : B ∈ supportedOperators X S)
    (hmC : C ∈ supportedOperators X D) (hmF : F ∈ supportedOperators X S)
    (hd : Disjoint D S)
    (hl : A + B ≤ H) (hu : H ≤ A + B + w • 1)
    (hl' : C + F ≤ H) (hu' : H ≤ C + F + w • 1)
    (i j : Config X) (he : ha.eigenvalues i + hb.eigenvalues j ≤ E) :
    hc.eigenvalues i + hf.eigenvalues j ≤ E := by
  let R (t : ℝ) := (1 - t) • A + t • C
  let T (t : ℝ) := (1 - t) • B + t • F
  have hR (t) : (R t).IsHermitian :=
    (ha.smul (IsSelfAdjoint.all _)).add (hc.smul (IsSelfAdjoint.all _))
  have hT (t) : (T t).IsHermitian :=
    (hb.smul (IsSelfAdjoint.all _)).add (hf.smul (IsSelfAdjoint.all _))
  let f (t : ℝ) := (hR t).eigenvalues i + (hT t).eigenvalues j
  have hcont : Continuous f := (Matrix.eigenvalues_line ha hc i).add
    (Matrix.eigenvalues_line hb hf j)
  have hzero : f 0 ≤ E := by simpa [f, R, T] using he
  suffices f 1 ≤ E by simpa [f, R, T] using this
  refine h.le_of_continuous hw hcont (fun t ht ↦ ?_) hzero
  have ht' := sub_nonneg.mpr ht.2
  have hm : R t + T t = (1 - t) • (A + B) + t • (C + F) := by
    simp only [R, T, smul_add]
    abel
  have hc' (Y : Matrix (Config X) (Config X) ℂ) :=
    Convex.combo_self (show 1 - t + t = 1 by ring) Y
  refine ⟨R t + T t, (hR t).add (hT t), ?_, ?_, ?_⟩
  · rw [hm]
    exact (add_le_add (smul_le_smul_of_nonneg_left hl ht')
      (smul_le_smul_of_nonneg_left hl' ht.1)).trans_eq (hc' H)
  · have hge := add_le_add (smul_le_smul_of_nonneg_left hu ht')
      (smul_le_smul_of_nonneg_left hu' ht.1)
    rw [hc' H, smul_add (1 - t) (A + B), smul_add t (C + F),
      add_add_add_comm, hc' (w • 1), ← hm] at hge
    exact hge
  · apply add_mem_spectrum_of_disjoint (hR t) (hT t) _ _ hd
    · exact (hR t).spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i
    · exact (hT t).spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self j
    · exact add_mem (by rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hmA)
        (by rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hmC)
    · exact add_mem (by rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hmB)
        (by rw [← Complex.coe_smul]; exact SMulMemClass.smul_mem _ hmF)

/-- Insensitivity of a cutoff to one subsystem is preserved between
two decoupled Hamiltonians on the same partition whenever both
belong to the same one-sided perturbation window. -/
theorem cutInsensitive_transfer {hH : H.IsHermitian} (h : hH.SpectralCut E δ) (hw : w < δ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hf : F.IsHermitian)
    (hmA : A ∈ supportedOperators X D) (hmB : B ∈ supportedOperators X S)
    (hmC : C ∈ supportedOperators X D) (hmF : F ∈ supportedOperators X S)
    (hd : Disjoint D S)
    (hl : A + B ≤ H) (hu : H ≤ A + B + w • 1)
    (hl' : C + F ≤ H) (hu' : H ≤ C + F + w • 1)
    (hp : CutInsensitive A B E) : CutInsensitive C F E := by
  rw [cutInsensitive_iff ha hb] at hp
  rw [cutInsensitive_iff hc hf]
  intro i j he i'
  have ho := ordered_pair_le hH h hw hc hf ha hb hmC hmF hmA hmB hd hl' hu' hl hu i j he
  exact ordered_pair_le hH h hw ha hb hc hf hmA hmB hmC hmF hd hl hu hl' hu' i' j
    (hp i j ho i')

/-- For three independent regions, insensitivity to each of the first
two implies insensitivity to their union. -/
theorem cutInsensitive_add {R : Finset V}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian)
    (hmA : A ∈ supportedOperators X D) (hmB : B ∈ supportedOperators X S)
    (hmC : C ∈ supportedOperators X R)
    (hDS : Disjoint D S) (hDR : Disjoint D R) (hSR : Disjoint S R)
    (h₁ : CutInsensitive A (B + C) E) (h₂ : CutInsensitive B (A + C) E) :
    CutInsensitive (A + B) C E := by
  intro x hx z hz he x' hx'
  have hm := commute_of_mem_supportedOperators_of_disjoint hmA hmB hDS
  obtain ⟨a, hae, b, hbe, rfl⟩ := ha.exists_add_of_mem_spectrum hb hm hx
  obtain ⟨a', hae', b', hbe', rfl⟩ := ha.exists_add_of_mem_spectrum hb hm hx'
  have he' := h₁ a hae _ (add_mem_spectrum_of_disjoint hb hc hmB hmC hSR hbe hz)
    (by linarith) a' hae'
  have he'' := h₂ b hbe _ (add_mem_spectrum_of_disjoint ha hc hmA hmC hDR hae' hz)
    (by linarith) b' hbe'
  linarith

end ManyBody
