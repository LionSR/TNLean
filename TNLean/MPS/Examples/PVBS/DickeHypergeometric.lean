/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.LayerAverages
public import TNLean.MPS.Examples.PVBS.DickeLayerGap
public import TNLean.MPS.Examples.PVBS.DickeAdmissible

/-!
# A scalar relaxation for a unique Dicke ground state

All Dicke energies of a Hamiltonian of arity at most `L` come from
the same sequence of `L+1` local means. Its oscillation is bounded by
the total centered width, with arbitrary scalar centers. The resulting
linear inequalities require no spatial symmetry, charge conservation or
frustration freeness. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody Finset Hypergeometric
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor.Dicke

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
  {T : ι → Finset V} {Φ : Interaction (fun _ : V ↦ Fin 2) T}
  {k L N : ℕ} {E δ : ℝ}

/-- Take an arbitrary common arity bound. Up to a scalar shift the
negative layer energies are a hypergeometric transform of bounded
rewards. This also works for non-Hermitian summands. -/
theorem exists_sectorRow_rewards (Φ : Interaction (fun _ : V ↦ Fin 2) T)
    (hL : L ≤ Fintype.card V) (hT : ∀ t, (T t).card ≤ L) (b : Bool) (c : ι → ℂ) :
    ∃ (x : ℕ → ℝ) (C : ℝ),
      (∀ i, x i ∈ Set.Icc 0 (2 * ∑ t, ‖Φ.term t - c t • 1‖)) ∧ ∀ j,
      total (Fintype.card V) L j x = ∑ A ∈ (univ : Finset V).powersetCard j,
        (C - sectorRow Φ.hamiltonian b A) := by
  choose D hD using fun t ↦ exists_subsuperset_card_eq (subset_univ (T t)) (hT t)
    (hL.trans_eq card_univ.symm)
  have hd (t) : (D t).card = L := (hD t).2.2
  let H (t) := Φ.term t - c t • 1
  let f (t) (A) := ‖H t‖ - sectorRow (H t) b A
  have hm (t) : H t ∈ supportedOperators (fun _ : V ↦ Fin 2) (D t) :=
    sub_mem (supportedOperators_mono (hD t).1 (Φ.mem t))
      (SMulMemClass.smul_mem (c t) (one_mem _))
  have hf (t) : IsLocalOn (f t) (D t) := fun A B h ↦
    congrArg (‖H t‖ - ·) (isLocalOn_sectorRow (hm t) b A B h)
  have hb (t) (i : ℕ) : ∑ B ∈ (D t).powersetCard i, f t B ∈
      Set.Icc 0 ((L.choose i : ℝ) * (2 * ‖H t‖)) := by
    have h := abs_le.mp (abs_sum_sectorRow_le (hm t) b i)
    rw [hd] at h
    simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, card_powersetCard, hd, Set.mem_Icc]
    constructor <;> linarith only [h.1, h.2]
  obtain ⟨x, hx, he⟩ := exists_hypergeometric_of_local D hd f hf
    (fun t ↦ 2 * ‖H t‖) (fun _ ↦ by positivity) hb
  refine ⟨x, ∑ t, (‖H t‖ + (c t).re), ?_, fun j ↦ ?_⟩
  · simpa only [← mul_sum] using hx
  rw [← he]
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [f, H, sectorRow_sub_smul_one, LocalInteraction.hamiltonian, sectorRow_sum,
    sum_sub_distrib, sum_add_distrib]
  ring

/-- Compare a unique ground energy with every other Dicke trial. -/
theorem exists_hypergeometric_of_gap (b : Bool) (hk : k ≤ Fintype.card V)
    (hL : L ≤ Fintype.card V) (hT : ∀ t, (T t).card ≤ L)
    (hH : Φ.hamiltonian.IsHermitian) (hg : IsGapped Φ.hamiltonian E δ)
    (hs : groundSpace Φ.hamiltonian E =
      Submodule.span ℂ {state V (sectorWeight b (Fintype.card V) k)}) (c : ι → ℂ) :
    ∃ (x : ℕ → ℝ) (e : ℝ), (∀ i, x i ∈ Set.Icc 0 (2 * ∑ t, ‖Φ.term t - c t • 1‖)) ∧
      total (Fintype.card V) L k x = ((Fintype.card V).choose k : ℝ) * e ∧
      ∀ j ≤ Fintype.card V, k ≠ j →
        total (Fintype.card V) L j x ≤ ((Fintype.card V).choose j : ℝ) * (e - δ) := by
  obtain ⟨x, C, hx, he⟩ := exists_sectorRow_rewards Φ hL hT b c
  refine ⟨x, C - E, hx, ?_, fun j hj hn ↦ ?_⟩
  · have hψ : state V (sectorWeight b (Fintype.card V) k) ∈ groundSpace Φ.hamiltonian E :=
      by rw [hs]; exact Submodule.mem_span_singleton_self _
    rw [he, sum_sub_distrib, sum_congr (s₁ := (univ : Finset V).powersetCard k) rfl
      (fun A hA ↦ sectorRow_of_mem_groundSpace b hψ A (mem_powersetCard.mp hA).2)]
    simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, mul_sub]
  · have hu := layer_energy_lower b hk hH hg hs hj hn
    rw [he]
    simp only [sectorRow_sub_smul_one, Complex.ofReal_re, sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_powersetCard, card_univ] at hu ⊢
    linarith only [hu]

variable [NeZero N]

/-- A necessary finite linear program for any feasible gap. The local
reward sequence can be chosen for either particles or holes. -/
theorem AdmitsGap.exists_hypergeometric {m : ℕ} (h : AdmitsGap N k L δ)
    (hL : L ≤ N) (b : Bool) (hm : m ≤ N) (hk : sectorWeight b N m = k) :
    ∃ (x : ℕ → ℝ) (e : ℝ), (∀ i, x i ∈ Set.Icc 0 (N : ℝ)) ∧
      total N L m x = (N.choose m : ℝ) * e ∧
      ∀ j ≤ N, m ≠ j → total N L j x ≤ (N.choose j : ℝ) * (e - δ) := by
  obtain ⟨_, _, _, _, Φ, c, E, hT, hc, hh, hg, hs⟩ := h
  have ha := exists_hypergeometric_of_gap b (V := Fin N) (k := m) (by simpa)
    (L := L) (by simpa) (fun t ↦ (hT t).card_le) hh hg (by simpa [hk]) c
  rw [Fintype.card_fin] at ha
  obtain ⟨x, e, hx, he⟩ := ha
  exact ⟨x, e, fun i ↦ ⟨(hx i).1, (hx i).2.trans hc⟩, he⟩

end MPSTensor.Dicke
