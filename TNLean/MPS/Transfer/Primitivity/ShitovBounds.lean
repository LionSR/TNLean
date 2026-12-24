/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
public import TNLean.MPS.Transfer.Primitivity.Definitions
public import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.Inequality.Shitov
import TNLean.MPS.Transfer.Primitivity.ImpliesStronglyIrreducible
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Shitov's quadratic quantum Wielandt bounds for MPS tensors

This file applies QICLean's formalization of Shitov's quadratic quantum Wielandt theorem
(`QICLean.Kraus.Wielandt.Inequality.Shitov`) to the primitivity, block injectivity and
indices of MPS tensors.

For any normal matrix product tensor `A : MPTensor α (Fin D)` (with no normalization assumed),
QICLean's `Kraus.wordSpan_eq_top_of_isNormal_of_shitov_bound` proves `Kraus.wordSpan A k = ⊤`
for every `k ≥ D ^ 2 + 2 * D - 3`. When `D = 1`, `D ^ 2 + 2 * D - 3 = 0`, whereas the MPS
indices `MPSTensor.iIndex`, `MPSTensor.qIndex` and positive block-injectivity lengths follow
the positive word-length convention of arXiv:0909.5347 (`L ≥ 1`). Accordingly, the uniform
positive threshold is `max 1 (D ^ 2 + 2 * D - 3)`, which equals `D ^ 2 + 2 * D - 3` whenever
`2 ≤ D` and `1` when `D ≤ 1`.

## Main results

### Block injectivity and blocked-tensor injectivity

* `MPSTensor.isNBlkInjective_of_isNormal_of_bondDim_le_shitov`: monotonicity in the bond
  dimension — any normal tensor with `D ≤ K` is `L`-block injective for every
  `L ≥ K ^ 2 + 2 * K - 3`.
* `MPSTensor.isNBlkInjective_of_isNormal_shitov`: any normal tensor is `k`-block injective for
  every `k ≥ max 1 (D ^ 2 + 2 * D - 3)`.
* `MPSTensor.isNBlkInjective_shitov_of_isNormal` and
  `MPSTensor.isNBlkInjective_shitov_of_isNormal_of_two_le`: exact block injectivity at
  `max 1 (D ^ 2 + 2 * D - 3)` (and `D ^ 2 + 2 * D - 3` for `2 ≤ D`).
* `MPSTensor.isInjective_block_of_isNormal_shitov`: one-site injectivity of the blocked tensor
  `Kraus.block A k` for every `k ≥ D ^ 2 + 2 * D - 3`.
* `MPSTensor.exists_pos_isNBlkInjective_le_shitov_of_isNormal`: existence of a positive
  block-injectivity length at most `max 1 (D ^ 2 + 2 * D - 3)`, sharpening the quartic
  `D ^ 4` bound and removing the left-canonical hypothesis.

### Channel indices `i(A)` and `q(E_A)`

* `MPSTensor.iIndex_eq_max_one_wielandtIndex` and `MPSTensor.iIndex_eq_wielandtIndex_of_two_le`:
  exact comparison between TNLean's positive-length index `MPSTensor.iIndex` and QICLean's
  `Kraus.wielandtIndex`.
* `MPSTensor.iIndex_le_shitov_of_isNormal` and `MPSTensor.iIndex_le_shitov_of_isNormal_of_two_le`:
  `iIndex A ≤ max 1 (D ^ 2 + 2 * D - 3)` (and `≤ D ^ 2 + 2 * D - 3` for `2 ≤ D`).
* `MPSTensor.qIndex_le_shitov_of_isNormal`, `MPSTensor.qIndex_le_shitov_of_isNormal_of_two_le`,
  `MPSTensor.qIndex_le_shitov_of_isPrimitive`, and
  `MPSTensor.qIndex_le_shitov_of_isPrimitive_of_two_le`: quadratic upper bounds on the
  primitivity index `qIndex A`.

### Normality characterization and simultaneous blocking

* `MPSTensor.normality_tfae_shitov` and `MPSTensor.normality_tfae_shitov_of_two_le`:
  four-way equivalence of normality using Shitov's quadratic length in place of `D ^ 4`,
  without finiteness of the physical alphabet or positive bond dimension.
* `MPSTensor.forall_isNBlkInjective_shitov_of_isNormal` and
  `MPSTensor.exists_common_isNBlkInjective_of_isNormal_shitov`: a single quadratic length
  `max 1 (Dmax ^ 2 + 2 * Dmax - 3)` simultaneously makes every tensor in a family of normal
  tensors block injective, replacing the product of individual lengths.

## References

* Yaroslav Shitov, *Growth in Matrix Algebras and a Conjecture of Pérez-García, Verstraete,
  Wolf and Cirac*, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6.
* Sanz, Pérez-García, Wolf, Cirac, *A quantum version of Wielandt's inequality*,
  arXiv:0909.5347, Proposition 1 and Proposition 3.
* Cirac, Pérez-García, Schuch, Verstraete, *Matrix product density operators: renormalization
  fixed points and boundary theories*, arXiv:1606.00608, Section II.
-/

@[expose] public section

open scoped Matrix BigOperators
open Filter

namespace MPSTensor

variable {α : Type*} {D : ℕ}

private lemma shitovBound_mono {D K : ℕ} (hDK : D ≤ K) :
    D ^ 2 + 2 * D - 3 ≤ K ^ 2 + 2 * K - 3 :=
  Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.pow_le_pow_left hDK 2) (Nat.mul_le_mul_left 2 hDK)) 3

private lemma max_one_shitov_eq_of_two_le {D : ℕ} (hD : 2 ≤ D) :
    max 1 (D ^ 2 + 2 * D - 3) = D ^ 2 + 2 * D - 3 := by
  have hsq : 4 ≤ D ^ 2 := by nlinarith
  omega

/-! ## Block injectivity and blocked-tensor injectivity -/

/-- Monotonicity of Shitov's quadratic bound in the bond dimension: a normal tensor of bond
dimension `D ≤ K` is `L`-block injective for every `L ≥ K ^ 2 + 2 * K - 3`, with no
normalization or alphabet-finiteness assumption.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem isNBlkInjective_of_isNormal_of_bondDim_le_shitov {K L : ℕ}
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A)
    (hDK : D ≤ K) (hL : K ^ 2 + 2 * K - 3 ≤ L) :
    Kraus.IsNBlkInjective A L :=
  Kraus.wordSpan_eq_top_of_isNormal_of_shitov_bound A hA
    ((shitovBound_mono hDK).trans hL)

/-- A normal MPS tensor of bond dimension `D` is `k`-block injective for every length
`k ≥ max 1 (D ^ 2 + 2 * D - 3)`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem isNBlkInjective_of_isNormal_shitov
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A)
    {k : ℕ} (hk : max 1 (D ^ 2 + 2 * D - 3) ≤ k) :
    Kraus.IsNBlkInjective A k :=
  Kraus.wordSpan_eq_top_of_isNormal_of_shitov_bound A hA
    ((le_max_right 1 _).trans hk)

/-- A normal MPS tensor of bond dimension `D` is block injective at the positive Shitov length
`max 1 (D ^ 2 + 2 * D - 3)`, with no trace-preserving normalization or finiteness hypothesis.

This is the quadratic sharpening of `MPSTensor.isNBlkInjective_pow_four_of_isNormal`.
Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem isNBlkInjective_shitov_of_isNormal
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A) :
    Kraus.IsNBlkInjective A (max 1 (D ^ 2 + 2 * D - 3)) :=
  isNBlkInjective_of_isNormal_shitov A hA le_rfl

/-- For bond dimension `D ≥ 2`, a normal MPS tensor is block injective at the exact positive
Shitov length `D ^ 2 + 2 * D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem isNBlkInjective_shitov_of_isNormal_of_two_le
    (A : MPTensor α (Fin D)) (hD : 2 ≤ D) (hA : Kraus.IsNormal A) :
    Kraus.IsNBlkInjective A (D ^ 2 + 2 * D - 3) := by
  simpa only [max_one_shitov_eq_of_two_le hD] using
    isNBlkInjective_shitov_of_isNormal A hA

/-- Blocking a normal MPS tensor of bond dimension `D` over any `k ≥ D ^ 2 + 2 * D - 3` sites
produces a one-site injective tensor.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem isInjective_block_of_isNormal_shitov
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A)
    {k : ℕ} (hk : D ^ 2 + 2 * D - 3 ≤ k) :
    Kraus.IsInjective (Kraus.block A k) :=
  (Kraus.isNBlkInjective_iff_isInjective_block A k).1
    (Kraus.wordSpan_eq_top_of_isNormal_of_shitov_bound A hA hk)

/-- Every normal MPS tensor admits a positive block-injectivity length at most
`max 1 (D ^ 2 + 2 * D - 3)`, with no left-canonical normalization or positive-dimension
hypothesis.

This sharpens `MPSTensor.exists_pos_isNBlkInjective_le_pow_four_of_isNormal_leftCanonical`
from `D ^ 4` to `max 1 (D ^ 2 + 2 * D - 3)`.
Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem exists_pos_isNBlkInjective_le_shitov_of_isNormal
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A) :
    ∃ L : ℕ, 0 < L ∧ L ≤ max 1 (D ^ 2 + 2 * D - 3) ∧
      Kraus.IsNBlkInjective A L :=
  ⟨max 1 (D ^ 2 + 2 * D - 3), by omega, le_rfl,
    isNBlkInjective_shitov_of_isNormal A hA⟩

/-! ## Comparison of `iIndex` with `Kraus.wielandtIndex` and quadratic index bounds -/

/-- Exact comparison between TNLean's positive-length full-Kraus-rank index `iIndex`
(arXiv:0909.5347) and QICLean's nonnegative threshold `Kraus.wielandtIndex` for a normal
tensor: `iIndex A = max 1 (Kraus.wielandtIndex A)`. -/
theorem iIndex_eq_max_one_wielandtIndex
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A) :
    iIndex A = max 1 (Kraus.wielandtIndex A) := by
  have hne : {n : ℕ | 0 < n ∧ Kraus.wordSpan A n = ⊤}.Nonempty := hA
  have hmem := Nat.sInf_mem hne
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega,
      Kraus.hasFullWordSpanFrom_wielandtIndex A hA _ (le_max_right 1 _)⟩
  · refine max_le hmem.1 ?_
    exact Kraus.wielandtIndex_minimal A fun m hm =>
      Kraus.isNBlkInjective_of_le hmem.1 hmem.2 hm

/-- For bond dimension `D ≥ 2`, a normal tensor has `Kraus.wordSpan A 0 ≠ ⊤`, so
`MPSTensor.iIndex A` coincides with `Kraus.wielandtIndex A`. -/
theorem iIndex_eq_wielandtIndex_of_two_le
    (A : MPTensor α (Fin D)) (hD : 2 ≤ D) (hA : Kraus.IsNormal A) :
    iIndex A = Kraus.wielandtIndex A := by
  have : NeZero D := ⟨by omega⟩
  rw [iIndex_eq_max_one_wielandtIndex A hA]
  have hpos : 1 ≤ Kraus.wielandtIndex A := by
    by_contra hlt
    have hfull0 : Kraus.wordSpan A 0 = ⊤ := by
      have hfrom := Kraus.hasFullWordSpanFrom_wielandtIndex A hA 0 (by omega)
      exact hfrom
    exact Kraus.wordSpan_zero_ne_top_of_two_le A hD hfull0
  exact max_eq_right hpos

/-- Shitov's quadratic bound on the full-Kraus-rank index `i(A)` for any normal MPS tensor:
`iIndex A ≤ max 1 (D ^ 2 + 2 * D - 3)`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem iIndex_le_shitov_of_isNormal
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A) :
    iIndex A ≤ max 1 (D ^ 2 + 2 * D - 3) := by
  rw [iIndex_eq_max_one_wielandtIndex A hA]
  exact max_le_max_left 1 (Kraus.wielandtIndex_le_shitov A hA)

/-- Shitov's quadratic bound on the full-Kraus-rank index `i(A)` for a normal MPS tensor
with bond dimension `D ≥ 2`: `iIndex A ≤ D ^ 2 + 2 * D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem iIndex_le_shitov_of_isNormal_of_two_le
    (A : MPTensor α (Fin D)) (hD : 2 ≤ D) (hA : Kraus.IsNormal A) :
    iIndex A ≤ D ^ 2 + 2 * D - 3 := by
  rw [← max_one_shitov_eq_of_two_le hD]
  exact iIndex_le_shitov_of_isNormal A hA

/-- Shitov's quadratic bound on the primitivity index `q(E_A)` for any normal MPS tensor:
`qIndex A ≤ max 1 (D ^ 2 + 2 * D - 3)`. No trace-preserving normalization is required
because `qIndex A ≤ iIndex A` holds for every normal tensor (`MPSTensor.qIndex_le_iIndex`).

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6;
arXiv:0909.5347, Proposition 1. -/
theorem qIndex_le_shitov_of_isNormal
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNormal A) :
    qIndex A ≤ max 1 (D ^ 2 + 2 * D - 3) :=
  (qIndex_le_iIndex A hA).trans (iIndex_le_shitov_of_isNormal A hA)

/-- Shitov's quadratic bound on the primitivity index `q(E_A)` for a normal MPS tensor
with bond dimension `D ≥ 2`: `qIndex A ≤ D ^ 2 + 2 * D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6;
arXiv:0909.5347, Proposition 1. -/
theorem qIndex_le_shitov_of_isNormal_of_two_le
    (A : MPTensor α (Fin D)) (hD : 2 ≤ D) (hA : Kraus.IsNormal A) :
    qIndex A ≤ D ^ 2 + 2 * D - 3 := by
  rw [← max_one_shitov_eq_of_two_le hD]
  exact qIndex_le_shitov_of_isNormal A hA

/-- Shitov's quadratic bound on the primitivity index `q(E_A)` for a left-canonical MPS tensor
whose transfer map is irreducible and peripherally primitive:
`qIndex A ≤ max 1 (D ^ 2 + 2 * D - 3)`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6;
arXiv:0909.5347, Propositions 1 and 3. -/
theorem qIndex_le_shitov_of_isPrimitive [Fintype α] [NeZero D]
    (A : MPTensor α (Fin D))
    (hNorm : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (hPrim : IsPrimitive (Kraus.mapLM A)) :
    qIndex A ≤ max 1 (D ^ 2 + 2 * D - 3) :=
  qIndex_le_shitov_of_isNormal A
    (Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive A hNorm hIrr hPrim)

/-- Shitov's quadratic bound on the primitivity index `q(E_A)` for a left-canonical MPS tensor
of bond dimension `D ≥ 2` whose transfer map is irreducible and peripherally primitive:
`qIndex A ≤ D ^ 2 + 2 * D - 3`.

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6;
arXiv:0909.5347, Propositions 1 and 3. -/
theorem qIndex_le_shitov_of_isPrimitive_of_two_le [Fintype α]
    (A : MPTensor α (Fin D)) (hD : 2 ≤ D)
    (hNorm : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : IsIrreducibleMap (Kraus.mapLM A))
    (hPrim : IsPrimitive (Kraus.mapLM A)) :
    qIndex A ≤ D ^ 2 + 2 * D - 3 := by
  have : NeZero D := ⟨by omega⟩
  rw [← max_one_shitov_eq_of_two_le hD]
  exact qIndex_le_shitov_of_isPrimitive A hNorm hIrr hPrim

/-! ## Equivalent forms of normality at Shitov's quadratic length -/

/-- **Normality, four equivalent forms (Shitov quadratic threshold).** With no normalization,
finiteness, or positive-dimension assumption, the following are equivalent:
1. `Kraus.IsNormal A`: some positive length has full word span;
2. all sufficiently long word spans are full;
3. the word span of length `max 1 (D ^ 2 + 2 * D - 3)` is full;
4. the tensor blocked over some positive number of sites is injective.

This sharpens `MPSTensor.normality_tfae` by replacing `D ^ 4` with `max 1 (D ^ 2 + 2 * D - 3)`.
Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem normality_tfae_shitov (A : MPTensor α (Fin D)) :
    List.TFAE
      [Kraus.IsNormal A,
       ∀ᶠ N in Filter.atTop, Kraus.wordSpan A N = ⊤,
       Kraus.IsNBlkInjective A (max 1 (D ^ 2 + 2 * D - 3)),
       ∃ L, 0 < L ∧ Kraus.IsInjective (Kraus.block A L)] := by
  have hpos : 0 < max 1 (D ^ 2 + 2 * D - 3) := by omega
  tfae_have 1 → 3 := fun h => isNBlkInjective_shitov_of_isNormal A h
  tfae_have 3 → 2 := fun h =>
    Filter.eventually_atTop.mpr
      ⟨max 1 (D ^ 2 + 2 * D - 3), fun m hm => Kraus.isNBlkInjective_of_le hpos h hm⟩
  tfae_have 2 → 1 := fun h => by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
    exact ⟨max N 1, by omega, hN _ (le_max_left _ _)⟩
  tfae_have 1 → 4 := fun ⟨N, hN, h⟩ =>
    ⟨N, hN, (Kraus.isNBlkInjective_iff_isInjective_block A N).1 h⟩
  tfae_have 4 → 1 := fun ⟨N, hN, h⟩ =>
    ⟨N, hN, (Kraus.isNBlkInjective_iff_isInjective_block A N).2 h⟩
  tfae_finish

/-- **Normality, four equivalent forms for `D ≥ 2` at the exact Shitov length
`D ^ 2 + 2 * D - 3`.**

Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem normality_tfae_shitov_of_two_le (A : MPTensor α (Fin D)) (hD : 2 ≤ D) :
    List.TFAE
      [Kraus.IsNormal A,
       ∀ᶠ N in Filter.atTop, Kraus.wordSpan A N = ⊤,
       Kraus.IsNBlkInjective A (D ^ 2 + 2 * D - 3),
       ∃ L, 0 < L ∧ Kraus.IsInjective (Kraus.block A L)] := by
  simpa only [max_one_shitov_eq_of_two_le hD] using normality_tfae_shitov A

/-! ## Simultaneous quadratic blocking for families of normal tensors -/

/-- Any family of normal MPS tensors whose bond dimensions are bounded by `Dmax` is
simultaneously `L`-block injective at every length `L ≥ Dmax ^ 2 + 2 * Dmax - 3`.

No finiteness of the family or left-canonical normalization is needed.
Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem forall_isNBlkInjective_shitov_of_isNormal
    {ι : Type*} {dim : ι → ℕ} {Dmax L : ℕ}
    (blocks : (j : ι) → MPTensor α (Fin (dim j)))
    (hDim : ∀ j, dim j ≤ Dmax)
    (hNormal : ∀ j, Kraus.IsNormal (blocks j))
    (hL : Dmax ^ 2 + 2 * Dmax - 3 ≤ L) :
    ∀ j : ι, Kraus.IsNBlkInjective (blocks j) L :=
  fun j => isNBlkInjective_of_isNormal_of_bondDim_le_shitov
    (blocks j) (hNormal j) (hDim j) hL

/-- A finite family of normal MPS tensors admits a single positive common length
`L ≤ max 1 (Dmax ^ 2 + 2 * Dmax - 3)` (where `Dmax = Finset.univ.sup dim`) at which every
member is `L`-block injective and its `L`-blocked tensor is one-site injective.

Unlike the product-of-lengths construction, the common length is quadratic in `Dmax` and
independent of the number of blocks, with no left-canonical normalization assumed.
Source: Shitov, Annales Henri Poincaré (2026), DOI 10.1007/s00023-026-01728-6. -/
theorem exists_common_isNBlkInjective_of_isNormal_shitov
    {ι : Type*} [Fintype ι] {dim : ι → ℕ}
    (blocks : (j : ι) → MPTensor α (Fin (dim j)))
    (hNormal : ∀ j, Kraus.IsNormal (blocks j)) :
    ∃ L : ℕ, 0 < L ∧
      L ≤ max 1 ((Finset.univ.sup dim) ^ 2 + 2 * Finset.univ.sup dim - 3) ∧
      ∀ j : ι, Kraus.IsNBlkInjective (blocks j) L ∧
        Kraus.IsInjective (Kraus.block (blocks j) L) := by
  let Dmax := Finset.univ.sup dim
  let L := max 1 (Dmax ^ 2 + 2 * Dmax - 3)
  refine ⟨L, by omega, le_rfl, fun j => ?_⟩
  have hBlk : Kraus.IsNBlkInjective (blocks j) L :=
    forall_isNBlkInjective_shitov_of_isNormal blocks
      (fun k => Finset.le_sup (f := dim) (Finset.mem_univ k))
      hNormal (le_max_right 1 _) j
  exact ⟨hBlk, (Kraus.isNBlkInjective_iff_isInjective_block (blocks j) L).1 hBlk⟩

end MPSTensor
