/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Shift.RingShiftLift

/-!
# The shift on a ring of qudits

The left shift `T |n₁, n₂, …, n_N⟩ = |n₂, …, n_N, n₁⟩` on a ring of `N` qudits
(arXiv:2103.13367, `main.tex`, lines 226–234):

* `QuantumCircuit.isUnitaryCircuit_ringShift_kronecker`: with one ancilla per site, `T ⊗ T†` is
  the product `S′ S` of two layers of swaps, a circuit of depth two;
* `QuantumCircuit.not_isUnitaryCircuit_ringShift`: without ancillas, `T` is no circuit of depth
  `ℓ` with `2ℓ < N`.

## The ancilla model

The ancillas sit on a ring of `2N` sites, the system site `j` at the site `2j` and its ancilla
at the site `2j + 1`. In the source the ancilla `a_j` is attached to the site `s_j`, and the
swaps of `S` and `S′` act on `s_j` with `a_{j - 1}` and with `a_j`; on the ring of `2N` sites
these are the cells `{2j - 1, 2j}` and `{2j, 2j + 1}`, and both layers are layers of the ring
geometry. The ring with ports, whose gates between sites act only on port wires, does not hold
these swaps.

## The lower bound

A circuit of depth `ℓ` on the ring is lifted to an open chain of `2N` sites, two copies of the
ring placed one after the other, cut at the bond between the site `N - 1` of the second copy and
the site `0` of the first. Each gate on a cell `{r, r + 1}` away from the closing bond acts on
both copies; the gate on the closing bond acts on the sites `N - 1` and `N` of the chain.
Conjugation by the lift grows the left part of the chain by at most the depth (the open-chain
light cone). Away from the cut, the lift agrees with the circuit on the copy at those positions,
and conjugation by `T†` moves every site one step to the left. Together, conjugation by the lift
maps the operators on the first `2ℓ + 1` sites of the chain into the operators on the first
`2ℓ`; a unitary conjugation is injective on the finite-dimensional algebra of the first, so it
cannot do this. This replaces the index of the source by a counting of supports.
-/

@[expose] public section

open Matrix ManyBody
open scoped Kronecker

namespace QuantumCircuit

open RingShift

/-- **The shift is no circuit of depth below `N / 2`.** On a ring of `N ≥ 2` qudits of local
dimension at least two, the left shift is not a unitary circuit of depth `ℓ` with `2ℓ < N`.

The proof lifts a circuit of depth `ℓ` to an open chain of `2N` sites made of two copies of the
ring cut at one bond. Away from the cut, the lifted circuit acts on operators as the original
one, which moves single sites by one step; near the start of the chain the lifted circuit has
the light cone of an open chain. Together these map the operators on the first `2ℓ + 1` sites
of the chain into the operators on the first `2ℓ`, which no unitary conjugation does.

Source: arXiv:2103.13367, `main.tex`, lines 226–234 (`T ∉ QC_ℓ` for `ℓ < N/2`). The source
leaves `N ≥ 2` implicit: on a ring of one site the shift is the identity. -/
theorem not_isUnitaryCircuit_ringShift {N ℓ : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    [Nontrivial α] (hN : 2 ≤ N) (hℓ : 2 * ℓ + 1 ≤ N) :
    ¬IsUnitaryCircuit (Geometry.ring N) ℓ (ringShift N α) := by
  have : NeZero N := ⟨by omega⟩
  intro h
  obtain ⟨c, hd, hc⟩ := h.conjTranspose
  rw [ringShift, conjTranspose_sitePermOp] at hc
  have hshift : ∀ (D : Finset (Fin N)) Y, Y ∈ supportedOperators (fun _ : Fin N ↦ α) D →
      c.opᴴ * Y * c.op ∈ supportedOperators _ (D.image (finRotate N).symm) := fun D Y hY ↦ by
    have h₁ := sitePermOp_mul_mul_conjTranspose_mem_supportedOperators (α := α)
      (finRotate N).symm hY
    rwa [conjTranspose_sitePermOp, ← inv_inv (finRotate N).symm, ← conjTranspose_sitePermOp,
      inv_inv, ← hc] at h₁
  obtain ⟨hU, hZ, hY⟩ := circuit_step (α := α) hN c.layers c rfl
  have hwin : ∀ a (s : Fin N), a ≤ s.val → s ∈ ringWin (cA a) s.val s.val := fun a s has ↦
    mem_ringWin_iff.mpr (by rw [pos_site_cA has]; omega)
  have hsing : ∀ (s : Fin N) (M : Matrix α α ℂ),
      piKronecker (Function.update (fun _ ↦ (1 : Matrix α α ℂ)) s M) ∈
        supportedOperators (fun _ : Fin N ↦ α) {s} := fun s M ↦
    piKronecker_mem_supportedOperators fun w hw ↦
      Function.update_of_ne (Finset.notMem_singleton.mp hw) _ _
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ₁
  · -- Depth zero: conjugation by the circuit keeps each site and moves it.
    have hd0 : c.depth = 0 := by omega
    let s₀ : Fin N := ⟨0, by omega⟩
    have hW : ringWin (cA 0) 0 0 = {s₀} := by
      ext s
      rw [mem_ringWin_iff, pos_site_cA (Nat.zero_le _), Finset.mem_singleton, Fin.ext_iff]
      simp [s₀]
    have hne : (finRotate N).symm s₀ ≠ s₀ := fun h ↦ by
      have h2 := val_finRotate s₀
      rw [← h, Equiv.apply_symm_apply, h] at h2
      simp only [s₀] at h2
      split_ifs at h2
      omega
    refine false_of_conjTranspose_mul_mul_mem c.op_mem_unitaryGroup (Finset.mem_singleton_self s₀)
      (B := {(finRotate N).symm s₀}) (Finset.notMem_singleton.mpr hne.symm)
      fun Y hY' ↦ ⟨?_, by simpa using hshift _ Y hY'⟩
    rw [← hW] at hY' ⊢
    simpa [hd0] using (hY 0 0 0 Y (Nat.zero_le _) (by omega) (by omega) hY').1
  · -- Positive depth: the operators on the first `2ℓ + 1` sites of the chain move left.
    have hA : (⟨2 * ℓ, by omega⟩, 0) ∈ chainLeft N (2 * ℓ) := by
      rw [mem_chainLeft_iff]; simp [pos]
    have hB : (⟨2 * ℓ, by omega⟩, (0 : Fin 2)) ∉ chainLeft N (2 * ℓ - 1) := by
      rw [mem_chainLeft_iff]; simp [pos]; omega
    have hsite : ∀ v ∈ chainLeft N (2 * ℓ), ∀ M : Matrix α α ℂ,
        (chainProd c.layers)ᴴ * piKronecker (Function.update (fun _ ↦ (1 : Matrix α α ℂ)) v M) *
          chainProd c.layers ∈ supportedOperators _ (chainLeft N (2 * ℓ - 1)) := by
      rintro ⟨s, q⟩ hv M
      rw [mem_chainLeft_iff, pos] at hv
      have hq : q = 0 := by
        rcases val_fin_two q with h | h
        · exact Fin.ext h
        · simp only [h] at hv; omega
      subst hq
      simp only [Fin.val_zero, mul_zero, add_zero] at hv
      by_cases hsℓ : s.val < ℓ
      · refine supportedOperators_mono (fun w hw ↦ ?_) (hZ s.val _ (piKronecker_update_mem _ M
          (by rw [mem_chainLeft_iff]; simp [pos])))
        rw [mem_chainLeft_iff] at hw ⊢
        omega
      · have has : s.val - ℓ ≤ s.val := Nat.sub_le _ _
        have hcs : cA (s.val - ℓ) s = 0 := by simp [cA]
        obtain ⟨-, h₂⟩ := hY (s.val - ℓ) s.val s.val _ (by omega) (by omega) (by omega)
          (supportedOperators_mono (Finset.singleton_subset_iff.mpr (hwin _ s has)) (hsing s M))
        rw [lift_piKronecker_update, hcs] at h₂
        rw [h₂]
        refine supportedOperators_mono (fun w hw ↦ ?_)
          (lift_mem_supportedOperators _ (hshift {s} _ (hsing s M)))
        simp only [Finset.image_singleton, Finset.mem_singleton] at hw
        subst hw
        have h₃ := val_finRotate_symm (N := N) (s := s) (by omega)
        rw [mem_chainLeft_iff, pos_site_cA (by omega)]
        omega
    refine false_of_conjTranspose_mul_mul_mem hU hA hB fun Y hY' ↦ ?_
    have h₁ := conjTranspose_mul_mul_mem_of_forall_site hU hsite hY'
    exact ⟨supportedOperators_mono (fun w hw ↦ by
      rw [mem_chainLeft_iff] at hw ⊢; omega) h₁, h₁⟩
namespace RingShift

variable {N : ℕ} [NeZero N]

/-- The site `2j + q` of the ring of `2N` sites: the system site `j` for `q = 0`, and the
ancilla site `j` for `q = 1`. -/
def pairSite (v : Fin N × Fin 2) : Fin (2 * N) := ⟨2 * v.1.val + v.2.val, by omega⟩

/-- The swaps of the sites `k` and `k + 1` of the ring of `2N` sites for every `k ≡ p mod 2`. -/
def pairSwapFun (p : Fin 2) (v : Fin (2 * N)) : Fin (2 * N) :=
  if v.val % 2 = p.val then finRotate _ v else (finRotate _).symm v

theorem val_pairSwapFun (p : Fin 2) (v : Fin (2 * N)) :
    (pairSwapFun p v).val = if v.val % 2 = p.val then (if v.val + 1 = 2 * N then 0 else v.val + 1)
      else (if v.val = 0 then 2 * N - 1 else v.val - 1) := by
  unfold pairSwapFun
  split_ifs with h₁ h₂ h₂ <;> try rw [val_finRotate, ite_eq_left h₂]
  · rw [val_finRotate, ite_eq_right h₂]
  · have h := val_finRotate ((finRotate (2 * N)).symm v)
    rw [Equiv.apply_symm_apply] at h
    split_ifs at h <;> omega
  · have h := val_finRotate ((finRotate (2 * N)).symm v)
    rw [Equiv.apply_symm_apply] at h
    split_ifs at h <;> omega

theorem pairSwapFun_pairSwapFun (p : Fin 2) (v : Fin (2 * N)) :
    pairSwapFun p (pairSwapFun p v) = v := by
  have hp := p.isLt
  have hv := v.isLt
  apply Fin.ext
  rw [val_pairSwapFun, val_pairSwapFun]
  split_ifs <;> first | contradiction | omega

/-- The swaps of the sites `k` and `k + 1` of the ring of `2N` sites for every `k ≡ p mod 2`. -/
def pairSwap (p : Fin 2) : Equiv.Perm (Fin (2 * N)) :=
  ⟨pairSwapFun p, pairSwapFun p, pairSwapFun_pairSwapFun p, pairSwapFun_pairSwapFun p⟩

/-- The swap layer `S` (for `p = 1`, the swaps of `s_j` and `a_{j - 1}`) or `S′` (for `p = 0`,
the swaps of `s_j` and `a_j`) is a circuit of depth one. -/
theorem isUnitaryCircuit_pairSwap (α : Type) [Fintype α] [DecidableEq α] (p : Fin 2) :
    IsUnitaryCircuit (Geometry.ring (2 * N)) 1 (sitePermOp (α := α) (pairSwap p)) := by
  have hp := p.isLt
  have hcell : ∀ (b s : Fin (2 * N)), s ∈ (Geometry.ring (2 * N)).cell b ↔
      s = b ∨ s = finRotate _ b := fun b s ↦ by
    change s ∈ ({b, finRotate _ b} : Finset (Fin (2 * N))) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hrot := fun b : Fin (2 * N) ↦ val_finRotate b
  refine isUnitaryCircuit_sitePermOp_of_cells
    (Finset.univ.filter fun k : Fin (2 * N) ↦ k.val % 2 = p.val)
    (fun b hb b' hb' hbb' ↦ Finset.disjoint_left.mpr fun s hs hs' ↦ hbb' ?_) _
    (fun b hb s hs ↦ ?_) (fun v hv ↦ absurd ?_ hv)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
    have h₁ := hrot b
    have h₂ := hrot b'
    apply Fin.ext
    rcases (hcell b s).mp hs with rfl | rfl <;> rcases (hcell b' _).mp hs' with h | h <;>
      have := congrArg Fin.val h <;> split_ifs at h₁ h₂ <;> omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hcell]
    rcases (hcell b s).mp hs with rfl | rfl
    · right; exact ite_eq_left hb
    · left
      change pairSwapFun p _ = b
      unfold pairSwapFun
      have h₁ := hrot b
      rw [ite_eq_right (by split_ifs at h₁ <;> omega), Equiv.symm_apply_apply]
  · by_cases hv' : v.val % 2 = p.val
    · exact Finset.mem_biUnion.mpr ⟨v, by simpa using hv', (hcell v v).mpr (Or.inl rfl)⟩
    · refine Finset.mem_biUnion.mpr ⟨(finRotate _).symm v, ?_,
        (hcell _ v).mpr (Or.inr (Equiv.apply_symm_apply _ v).symm)⟩
      have h := hrot ((finRotate (2 * N)).symm v)
      rw [Equiv.apply_symm_apply] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at h <;> omega

theorem pairSwap_pairSite (v : Fin N × Fin 2) :
    pairSwap 0 (pairSwap 1 (pairSite v)) =
      pairSite (if v.2 = 0 then (finRotate N).symm v.1 else finRotate N v.1, v.2) := by
  obtain ⟨j, q⟩ := v
  apply Fin.ext
  change (pairSwapFun 0 (pairSwapFun 1 (pairSite (j, q)))).val = _
  rw [val_pairSwapFun, val_pairSwapFun]
  have hj := val_finRotate j
  have hj' := val_finRotate ((finRotate N).symm j)
  rw [Equiv.apply_symm_apply] at hj'
  rcases val_fin_two q with hq | hq <;> simp only [pairSite, hq, Fin.ext_iff, Fin.val_zero]
    <;> split_ifs at hj hj' ⊢ <;> simp_all <;> omega

/-- The system and ancilla configurations of a configuration of the ring of `2N` sites. -/
def splitConfig (α : Type) :
    Config (fun _ : Fin (2 * N) ↦ α) → Config (fun _ : Fin N ↦ α) × Config (fun _ : Fin N ↦ α) :=
  fun σ ↦ (fun j ↦ σ (pairSite (j, 0)), fun j ↦ σ (pairSite (j, 1)))

end RingShift

/-- **The shift with one ancilla per site is a circuit of depth two.** On the ring of `2N`
sites, the system site `j` at the site `2j` and its ancilla at the site `2j + 1`, the operator
`T ⊗ T†` is the product `S′ S` of two layers of swaps: `S` swaps every system site `s_j` with
the ancilla `a_{j - 1}`, and `S′` swaps it with the ancilla `a_j`.

The ancillas sit between the system sites, so that both swap layers act on cells of the ring,
as in the source, where `s_j`, `a_j` and `a_{j - 1}` neighbour one another.

Source: arXiv:2103.13367, `main.tex`, lines 226–234 (`T ⊗ T† = S′ S`). -/
theorem isUnitaryCircuit_ringShift_kronecker {N : ℕ} [NeZero N] (α : Type) [Fintype α]
    [DecidableEq α] :
    IsUnitaryCircuit (Geometry.ring (2 * N)) 2
      ((ringShift N α ⊗ₖ (ringShift N α)ᴴ).submatrix (splitConfig α) (splitConfig α)) := by
  have h := (isUnitaryCircuit_pairSwap α (N := N) 0).mul (isUnitaryCircuit_pairSwap α 1)
  rw [sitePermOp_mul] at h
  convert h using 1
  ext σ τ
  simp only [submatrix_apply, kroneckerMap_apply, ringShift, conjTranspose_sitePermOp,
    sitePermOp_apply, splitConfig, mul_ite, mul_one, mul_zero]
  have hsurj : ∀ v : Fin (2 * N), ∃ w, pairSite w = v := fun v ↦
    ⟨(⟨v.val / 2, by omega⟩, ⟨v.val % 2, by omega⟩), Fin.ext (by simp [pairSite]; omega)⟩
  rw [← ite_and]
  refine if_congr ⟨fun ⟨h₁, h₀⟩ ↦ funext fun v ↦ ?_, fun hτ ↦ ⟨funext fun j ↦ ?_,
    funext fun j ↦ ?_⟩⟩ rfl rfl
  · obtain ⟨⟨j, q⟩, rfl⟩ := hsurj v
    rw [Function.comp_apply, Equiv.Perm.mul_apply, pairSwap_pairSite]
    rcases val_fin_two q with hq | hq
    · obtain rfl : q = 0 := Fin.ext hq
      exact congrFun h₀ j
    · obtain rfl : q = 1 := Fin.ext hq
      simpa using congrFun h₁ j
  · have := congrFun hτ (pairSite (j, 1))
    rw [Function.comp_apply, Equiv.Perm.mul_apply, pairSwap_pairSite] at this
    simpa using this
  · have := congrFun hτ (pairSite (j, 0))
    rw [Function.comp_apply, Equiv.Perm.mul_apply, pairSwap_pairSite] at this
    simpa using this


end QuantumCircuit
