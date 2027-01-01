/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import QICLean.Analysis.Order.DensityMatrix
import QICLean.ManyBody.Hamiltonian.DisjointEigenvalue
public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Replacing a torus by disjoint copies of a smaller torus

For an arbitrary finite-range matrix on a square of offsets, cut a side-`n*m` torus into
`m²` copies of a side-`n` torus. The two Hamiltonians agree at every anchor except for two
strips in each copy. Their energy densities therefore differ by at most `4 r ‖h‖ / n`.

The copies have disjoint supports. This lets us attain their ground energies simultaneously
without any gap assumption on intermediate systems.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusEnergy

variable {n m r q : ℕ}

section Pattern

variable [NeZero n]

/-- The periodic embedding of an `r × r` pattern anchored at `v`. -/
def patch (hr : r ≤ n) (v : TorusVertex n n) :
    Fin r × Fin r ↪ TorusVertex n n where
  toFun a := v + ((a.1.val : ZMod n), (a.2.val : ZMod n))
  inj' := by
    intro a b h
    obtain ⟨hx, hy⟩ := Prod.mk.inj (add_left_cancel h)
    apply Prod.ext <;> apply Fin.ext
    · simpa only [ZMod.val_natCast_of_lt (a.1.isLt.trans_le hr),
        ZMod.val_natCast_of_lt (b.1.isLt.trans_le hr)] using congrArg ZMod.val hx
    · simpa only [ZMod.val_natCast_of_lt (a.2.isLt.trans_le hr),
        ZMod.val_natCast_of_lt (b.2.isLt.trans_le hr)] using congrArg ZMod.val hy

/-- A fixed local matrix on the square of offsets, with all its periodic translates.
Shorter-range interactions may be padded with identities inside the square. -/
noncomputable def hamiltonian (hr : r ≤ n)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ) :
    Matrix (TorusVertex n n → Fin q) (TorusVertex n n → Fin q) ℂ :=
  ∑ v, placeAlong (X := fun _ ↦ Fin q) (patch hr v) h

theorem isHermitian_hamiltonian (hr : r ≤ n)
    {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}
    (hh : h.IsHermitian) : (hamiltonian hr h).IsHermitian := by
  unfold IsHermitian hamiltonian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun v _ ↦ (isHermitian_placeAlong (patch hr v) hh).eq

theorem norm_hamiltonian_le (hr : r ≤ n)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ) :
    ‖hamiltonian hr h‖ ≤ (n : ℝ) ^ 2 * ‖h‖ := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ ↦ norm_placeAlong_le _ _).trans ?_)
  simp [TorusVertex, ZMod.card, sq]

end Pattern

section Blocks

variable [NeZero n] [NeZero m]

private def coord (i : ZMod m) (x : ZMod n) : ZMod (n * m) :=
  ↑(x.val + n * i.val)

private theorem coord_val (i : ZMod m) (x : ZMod n) :
    (coord i x).val = x.val + n * i.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < n + n * i.val := Nat.add_lt_add_right x.val_lt _
    _ = n * (i.val + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ i.val_lt

private theorem coord_inj {i j : ZMod m} {x y : ZMod n}
    (h : coord i x = coord j y) : i = j ∧ x = y := by
  have he := congrArg ZMod.val h
  rw [coord_val, coord_val] at he
  constructor
  · apply ZMod.val_injective
    simpa only [Nat.add_mul_div_left _ _ (NeZero.pos n), Nat.div_eq_of_lt x.val_lt,
      Nat.div_eq_of_lt y.val_lt, zero_add] using congrArg (· / n) he
  · apply ZMod.val_injective
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
      Nat.mod_eq_of_lt y.val_lt] using congrArg (· % n) he

private def block (i : TorusVertex m m) : TorusVertex n n ↪ TorusVertex (n * m) (n * m) where
  toFun v := (coord i.1 v.1, coord i.2 v.2)
  inj' := by
    intro x y h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact Prod.ext (coord_inj hx).2 (coord_inj hy).2

private theorem blocks_disjoint :
    Set.Pairwise (↑(univ : Finset (TorusVertex m m))) fun i j : TorusVertex m m ↦
      Disjoint (univ.map (block (n := n) i)) (univ.map (block (n := n) j)) := by
  intro i _ j _ hne
  rw [Finset.disjoint_left]
  intro v hv hw
  obtain ⟨x, -, rfl⟩ := mem_map.mp hv
  obtain ⟨y, -, he⟩ := mem_map.mp hw
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  exact hne (Prod.ext (coord_inj hx).1 (coord_inj hy).1).symm

private noncomputable def blocks :
    TorusVertex m m × TorusVertex n n ≃ TorusVertex (n * m) (n * m) :=
  Equiv.ofBijective (fun p ↦ block p.1 p.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      exact Prod.ext (Prod.ext (coord_inj hx).1 (coord_inj hy).1)
        (Prod.ext (coord_inj hx).2 (coord_inj hy).2)
    · simp only [TorusVertex, Fintype.card_prod, ZMod.card]
      ring)

omit [NeZero n] [NeZero m] in
private theorem coord_add (i : ZMod m) (x : ZMod n) (a : Fin r) (hx : x.val + r ≤ n) :
    coord i (x + (a.val : ZMod n)) = coord i x + (a.val : ZMod (n * m)) := by
  have h : x.val + (a.val : ZMod n).val < n := by
    rw [ZMod.val_natCast_of_lt (by omega : a.val < n)]
    omega
  simp only [coord, ZMod.val_add_of_lt h, ZMod.val_natCast_of_lt (by omega : a.val < n),
    Nat.cast_add]
  abel

private theorem patch_block (hr : r ≤ n) (hN : r ≤ n * m)
    (i : TorusVertex m m) (v : TorusVertex n n)
    (hx : v.1.val + r ≤ n) (hy : v.2.val + r ≤ n) :
    (patch hr v).trans (block i) = patch hN (block i v) := by
  ext a
  · exact coord_add i.1 v.1 a.1 hx
  · exact coord_add i.2 v.2 a.2 hy

private theorem edge_count (r n : ℕ) [NeZero n] :
    #{x : ZMod n | n < x.val + r} ≤ r := by
  refine le_trans (Finset.card_le_card_of_injOn (t := range r) (fun x : ZMod n ↦ n - 1 - x.val)
    ?_ ?_) (card_range _).le
  · intro x hx
    have h := (mem_filter.mp hx).2
    apply mem_range.mpr
    dsimp
    have := x.val_lt
    omega
  · intro x _ y _ he
    apply ZMod.val_injective
    have := x.val_lt
    have := y.val_lt
    dsimp at he
    omega

private noncomputable def copies (m : ℕ) [NeZero m]
    (H : Matrix (TorusVertex n n → Fin q) (TorusVertex n n → Fin q) ℂ) :
    Matrix (TorusVertex (n * m) (n * m) → Fin q) (TorusVertex (n * m) (n * m) → Fin q) ℂ :=
  ∑ i : TorusVertex m m, placeAlong (X := fun _ ↦ Fin q) (block i) H

private theorem boundary_sum {f : TorusVertex n n → ℝ} (r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, f v ≤ c) (hz : ∀ v, v.1.val + r ≤ n → v.2.val + r ≤ n → f v = 0) :
    ∑ v, f v ≤ 2 * r * n * c := by
  let g (x : ZMod n) : ℝ := if n < x.val + r then c else 0
  have hg : (∑ x, g x) ≤ r * c := by
    unfold g
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (edge_count _ _)) hc
  have hle (v : TorusVertex n n) : f v ≤ g v.1 + g v.2 := by
    unfold g
    have hv := h v
    split_ifs with hx hy hy
    · linarith
    · linarith
    · linarith
    · rw [hz v (not_lt.mp hx) (not_lt.mp hy)]
      norm_num
  refine (sum_le_sum (fun v _ ↦ hle v)).trans ?_
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Only translates meeting one of the two boundary strips can change. -/
private theorem norm_copies_sub_le (hr : r ≤ n) (hN : r ≤ n * m)
    (h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ) :
    ‖copies m (hamiltonian hr h) - hamiltonian hN h‖ ≤
      (m : ℝ) ^ 2 * (4 * r * n * ‖h‖) := by
  unfold copies hamiltonian
  rw [← Equiv.sum_comp (blocks (n := n) (m := m)),
    Fintype.sum_prod_type (α₁ := TorusVertex m m), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (m : ℝ) ^ 2 * (4 * r * n * ‖h‖) =
      ∑ _ : TorusVertex m m, 2 * (r : ℝ) * n * (2 * ‖h‖) := by
    simp only [sum_const, card_univ, TorusVertex, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  rw [hcard]
  apply sum_le_sum
  intro i _
  rw [placeAlong_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (boundary_sum r (by positivity) ?_ ?_)
  · intro v
    refine (norm_sub_le _ _).trans ?_
    rw [placeAlong_placeAlong, two_mul]
    exact add_le_add (norm_placeAlong_le _ _) (norm_placeAlong_le _ _)
  · intro v hx hy
    rw [placeAlong_placeAlong, patch_block hr hN i v hx hy]
    simp only [blocks, Equiv.ofBijective_apply, sub_self, norm_zero]

end Blocks

section Spectrum

open scoped ComplexOrder

variable {α : Type*} [Fintype α] [DecidableEq α] {A D : Matrix α α ℂ} {a d : ℝ}

/-- A trial eigenvector for `D` bounds any spectral lower bound for `A`. -/
private theorem variational_le (hA : (A - (a : ℂ) • 1).PosSemidef)
    {u : α → ℂ} (hu : u ≠ 0) (he : D *ᵥ u = (d : ℂ) • u) :
    a - d ≤ ‖A - D‖ := by
  have hpos := (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr hu)).1
  have h := (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg u)).1
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re] at h
  have hv : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
    rw [dotProduct_comm]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hb := (Complex.abs_re_le_norm _).trans (norm_star_dotProduct_mulVec_le (A - D) u)
  rw [← hv, sub_mulVec, he, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul] at hb
  exact le_of_mul_le_mul_right (by linarith [(abs_le.mp hb).2]) hpos

private theorem min_vector [Nonempty α] (hA : A.IsHermitian) :
    ∃ u : α → ℂ, star u ⬝ᵥ u = 1 ∧ A *ᵥ u = (minEigenvalue hA : ℂ) • u := by
  obtain ⟨i, hi⟩ := minEigenvalue_achieved hA
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_⟩
  · rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hA.eigenvectorBasis.inner_eq_one i
  · rw [hA.mulVec_eigenvectorBasis, hi, Complex.coe_smul]

private theorem eigenvector_of_local {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix (V → Fin q) (V → Fin q) ℂ} {S : Finset V}
    (h : HasLocalEigenvalue (X := fun _ ↦ Fin q) S D d) :
    ∃ u, u ≠ 0 ∧ D *ᵥ u = (d : ℂ) • u := by
  obtain ⟨P, -, ht, he⟩ := h
  have hcol : ∃ j, (fun i ↦ P i j) ≠ 0 := by
    by_contra! hc
    have hP : P = 0 := by ext i j; exact congrFun (hc j) i
    exact ht (by rw [hP, trace_zero])
  obtain ⟨j, hj⟩ := hcol
  refine ⟨_, hj, ?_⟩
  exact funext fun i ↦ congrArg (fun M ↦ M i j) he

end Spectrum

section GroundEnergy

open scoped ComplexOrder

variable [NeZero n] [NeZero m] [NeZero q]
  {H : Matrix (TorusVertex n n → Fin q) (TorusVertex n n → Fin q) ℂ}

/-- Each copy has a supported witness, the placement of a ground-state projector.
QICLean combines these on disjoint supports into a simultaneous witness. -/
private theorem copies_eigenvector (m : ℕ) [NeZero m] (hH : H.IsHermitian) :
    ∃ u, u ≠ 0 ∧ copies m H *ᵥ u = (((m : ℝ) ^ 2 * minEigenvalue hH : ℝ) : ℂ) • u := by
  obtain ⟨v, hv, he⟩ := min_vector hH
  have hi (i : TorusVertex m m) (_ : i ∈ univ) :
      HasLocalEigenvalue (X := fun _ ↦ Fin q) (univ.map (block (n := n) i))
        (placeAlong (block i) H) (minEigenvalue hH) := by
    refine ⟨placeAlong (block i) (vecMulVec v (star v)),
      placeAlong_mem_supportedOperators _ _, ?_, ?_⟩
    · rw [trace_placeAlong, trace_vecMulVec, dotProduct_comm, hv, mul_one]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    · rw [← placeAlong_mul, mul_vecMulVec, he, smul_vecMulVec, placeAlong_smul]
  have hj := HasLocalEigenvalue.sum hi blocks_disjoint
  have hsum : (∑ _ : TorusVertex m m, (minEigenvalue hH : ℂ)) =
      (((m : ℝ) ^ 2 * minEigenvalue hH : ℝ) : ℂ) := by
    simp [TorusVertex, nsmul_eq_mul, ZMod.card, sq]
  rw [hsum] at hj
  exact eigenvector_of_local hj

private theorem copies_lower (m : ℕ) [NeZero m] (hH : H.IsHermitian) :
    (copies m H - (((m : ℝ) ^ 2 * minEigenvalue hH : ℝ) : ℂ) • 1).PosSemidef := by
  have h := posSemidef_sum (univ : Finset (TorusVertex m m)) fun i _ ↦
    posSemidef_placeAlong (X := fun _ ↦ Fin q) (block (n := n) i)
      (sub_minEigenvalue_smul_one_posSemidef hH)
  simp only [placeAlong_sub, placeAlong_smul, placeAlong_one, sum_sub_distrib,
    ← Finset.sum_smul] at h
  simpa only [sum_const, card_univ, TorusVertex, Fintype.card_prod, ZMod.card, copies,
    Complex.ofReal_mul, Complex.ofReal_natCast, sq, nsmul_eq_mul, Nat.cast_mul] using h

/-- The unnormalized ground energies on the large torus and its disjoint copies differ
by at most the operator norm of the terms changed at the cuts. -/
private theorem ground_energy_copies (hH : H.IsHermitian)
    {A : Matrix (TorusVertex (n * m) (n * m) → Fin q)
      (TorusVertex (n * m) (n * m) → Fin q) ℂ}
    (hA : A.IsHermitian) :
    |(m : ℝ) ^ 2 * minEigenvalue hH - minEigenvalue hA| ≤ ‖copies m H - A‖ := by
  obtain ⟨u, hu, he⟩ := min_vector hA
  obtain ⟨v, hv, hd⟩ := copies_eigenvector m hH
  rw [abs_sub_le_iff]
  constructor
  · exact variational_le (copies_lower m hH) (by intro hu'; simp [hu'] at hu) he
  · rw [norm_sub_rev]
    exact variational_le (sub_minEigenvalue_smul_one_posSemidef hA) hv hd

end GroundEnergy

variable [NeZero q] {h : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}

/-- Ground energy per site of the periodic Hamiltonian. The value at sides too short for
the offsets is set to zero so that the sequence has domain `ℕ`. -/
noncomputable def energyDensity (hh : h.IsHermitian) (n : ℕ) : ℝ :=
  if hn : 0 < n ∧ r ≤ n then
    letI : NeZero n := ⟨hn.1.ne'⟩
    minEigenvalue (isHermitian_hamiltonian hn.2 hh) / (n : ℝ) ^ 2
  else 0

theorem energyDensity_eq [NeZero n] (hh : h.IsHermitian) (hr : r ≤ n) :
    energyDensity hh n = minEigenvalue (isHermitian_hamiltonian hr hh) / (n : ℝ) ^ 2 := by
  unfold energyDensity
  rw [dite_eq_left ⟨NeZero.pos _, hr⟩]

theorem energyDensity_multiple [NeZero n] [NeZero m] (hr : r ≤ n) (hh : h.IsHermitian) :
    |energyDensity hh n - energyDensity hh (n * m)| ≤ 4 * r * ‖h‖ / n := by
  have hN := hr.trans (Nat.le_mul_of_pos_right n (NeZero.pos m))
  have hcmp := (ground_energy_copies (isHermitian_hamiltonian hr hh)
    (isHermitian_hamiltonian hN hh)).trans (norm_copies_sub_le hr hN h)
  rw [energyDensity_eq hh hr, energyDensity_eq hh hN, Nat.cast_mul]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [abs_sub_le_iff] at hcmp ⊢
  constructor <;> field_simp <;> linarith only [hcmp.1, hcmp.2]

/-- Compare arbitrary volumes through their common multiple. -/
theorem energyDensity_sub_le (hn : 0 < n) (hr : r ≤ n) (hm : n ≤ m) (hh : h.IsHermitian) :
    |energyDensity hh n - energyDensity hh m| ≤ 8 * r * ‖h‖ / n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(hn.trans_le hm).ne'⟩
  have h₁ := energyDensity_multiple (m := m) hr hh
  have h₂ := energyDensity_multiple (m := n) (hr.trans hm) hh
  rw [Nat.mul_comm m n, abs_sub_comm] at h₂
  have hc : (4 * (r : ℝ) * ‖h‖) / m ≤ 4 * r * ‖h‖ / n :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hm)
  refine (abs_sub_le _ (energyDensity hh (n * m)) _).trans ?_
  exact (add_le_add h₁ (h₂.trans hc)).trans_eq (by ring)

/-- The energy per site is Lipschitz in the local interaction, uniformly in the side. -/
theorem energyDensity_lipschitz {k : Matrix (Fin r × Fin r → Fin q) (Fin r × Fin r → Fin q) ℂ}
    (hh : h.IsHermitian) (hk : k.IsHermitian) (n : ℕ) :
    |energyDensity hh n - energyDensity hk n| ≤ ‖h - k‖ := by
  by_cases hn : 0 < n ∧ r ≤ n
  · have : NeZero n := ⟨hn.1.ne'⟩
    have hx := isHermitian_hamiltonian hn.2 hh
    have hy := isHermitian_hamiltonian hn.2 hk
    obtain ⟨u, hu, heu⟩ := min_vector hx
    obtain ⟨v, hv, hev⟩ := min_vector hy
    have hsub : hamiltonian hn.2 (h - k) = hamiltonian hn.2 h - hamiltonian hn.2 k := by
      simp only [hamiltonian, placeAlong_sub, sum_sub_distrib]
    rw [energyDensity_eq hh hn.2, energyDensity_eq hk hn.2, ← sub_div, abs_div,
      abs_of_nonneg (sq_nonneg (n : ℝ)), div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn.1) _),
      mul_comm]
    refine le_trans ?_ (norm_hamiltonian_le hn.2 (h - k))
    rw [hsub, abs_sub_le_iff]
    constructor
    · exact variational_le (sub_minEigenvalue_smul_one_posSemidef hx)
        (by intro h'; simp [h'] at hv) hev
    · rw [norm_sub_rev]
      exact variational_le (sub_minEigenvalue_smul_one_posSemidef hy)
        (by intro h'; simp [h'] at hu) heu
  · simp [energyDensity, hn]

end TNLean.PEPS.TorusEnergy
