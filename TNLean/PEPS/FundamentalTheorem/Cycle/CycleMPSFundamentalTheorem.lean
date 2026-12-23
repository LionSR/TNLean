/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Region.CycleMPSInjectivity
import TNLean.PEPS.FundamentalTheorem.Cycle.CycleFundamentalTheorem
import TNLean.PEPS.FundamentalTheorem.Cycle.CycleMPSOverlapGauge
import TNLean.Algebra.CyclicSuccessor

/-!
# The Fundamental Theorem for translation-invariant normal MPS on a closed chain

This file delivers the matrix-level form of the closed-chain corollary of the
Fundamental Theorem for normal PEPS (arXiv:1804.04964, Section 3, first
corollary after the theorem labelled `normal`, lines 1585--1631 of
`Papers/1804.04964/paper_normal.tex`), specialized to one site-independent
tensor: two matrix tensors `A, B`, each `L`-block injective, generating the
same closed-chain state on `n ≥ 2L + 1` sites, are related by invertible
matrices `Z_v` (one per bond, `n + 1 ≡ 1`) with `B = Z_v⁻¹ A Z_{v+1}` at
every site (`fundamentalTheorem_normalMPS`).

The statement is the source corollary's conclusion — a family of per-bond
gauges — with the source's site-dependent families `{A_i}`, `{B_i}`
specialized to a single repeated tensor; the source's translation-invariant
corollary (lines 1624--1661: a single gauge `Z` and a constant `λ` with
`λ^n = 1`) refines this output and is not delivered here.

The existence clause carries the optimal system size `n ≥ 2L + 1` of the
source's alternative proof (line 1623 and Section `normal_alt`, the corollary
after Lemma 5): `fundamentalTheorem_normalMPS` delegates to the
overlapping-window corollary `fundamentalTheorem_normalMPS_of_overlap`.

The uniqueness clause `fundamentalTheorem_normalMPS_gauge_unique` carries the
same system size, as the source's uniqueness carries none of its own: the two
gauge families are compared directly, without cutting the chain into the
three injective arcs that the Section-`normal` route blocks it into.
Iterating both relations along a word `x` of length `L` gives
`B^x = Z_v⁻¹ A^x Z_{v+L}` and the same with `Z'`; since the products `A^x`
span the full matrix algebra, the comparison extends to every matrix `W`,
`Z_v⁻¹ W Z_{v+L} = Z'⁻¹_v W Z'_{v+L}`, so the two gauges at every
bond differ by a nonzero scalar (`gaugeFamily_bond_proportional`), and the
relation `B = Z_v⁻¹ A Z_{v+1}` pins the ratio of consecutive scalars against
the nonzero tensor `B`, merging them into one constant.


The matrix-level hypotheses match the source corollary: `0 < L` (implicit in
blocking `L` consecutive sites), positive bond dimension, `L`-block
injectivity of both tensors, and equality of the closed-chain coefficients at
the single size `n`.  A vanishing physical dimension is already excluded by
block injectivity.

It also contains the following results.

* `TNLean.PEPS.gaugeFamily_succ_proportional`,
  `TNLean.PEPS.fundamentalTheorem_normalMPS_translationInvariant`: the single-gauge form of the
  Fundamental Theorem for translation-invariant normal MPS.

## References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, first corollary after the theorem labelled `normal`, lines
  1585--1631 of `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

section CycleMPSFundamentalTheorem

open ManyBody (Edge)

open scoped Matrix

namespace TNLean
namespace PEPS

variable {n d D : ℕ}

section GaugeVertexFormula

variable [NeZero n]

/-- Reading a bond-pair assignment at the bond entering the site. -/
theorem cycleIncidentPairEquiv_symm_left (hn : 3 ≤ n) (v : Fin n) (p : Fin D × Fin D) :
    (cycleIncidentPairEquiv (D := D) hn v).symm p (cycleLeftIncident hn v) = p.1 :=
  ite_eq_left rfl

/-- Reading a bond-pair assignment at the bond leaving the site. -/
theorem cycleIncidentPairEquiv_symm_right (hn : 3 ≤ n) (v : Fin n) (p : Fin D × Fin D) :
    (cycleIncidentPairEquiv (D := D) hn v).symm p (cycleRightIncident hn v) = p.2 :=
  ite_eq_right (cycleLeftIncident_ne_cycleRightIncident hn v).symm

/-- The component of the cycle tensor at a bond-pair assignment is the matrix
entry at the pair. -/
theorem cycleTensorOfMPS_component_pair (hn : 3 ≤ n) (B : MPSTensor d D) (v : Fin n)
    (p : Fin D × Fin D) (σ : Fin d) :
    (cycleTensorOfMPS hn B).component v ((cycleIncidentPairEquiv (D := D) hn v).symm p) σ =
      B σ p.1 p.2 := by
  rw [cycleTensorOfMPS_component, cycleIncidentPairEquiv_symm_left,
    cycleIncidentPairEquiv_symm_right]

/-- **MPS injectivity is vertex injectivity on the cycle graph.** The cycle-graph tensor
carrying one copy of `A` at every site is vertex injective iff `A` is injective, with no
hypothesis beyond `3 ≤ n`, which is needed to form the cycle tensor. Source:
arXiv:1804.04964, injective MPS (`Papers/1804.04964/paper_normal.tex:196-205`) and
injective PEPS (`:979-981`). -/
theorem isVertexInjective_cycleTensorOfMPS_iff (hn : 3 ≤ n) (A : MPSTensor d D) :
    IsVertexInjective (cycleTensorOfMPS hn A) ↔ Kraus.IsInjective A := by
  have key : ∀ v : Fin n,
      LinearIndependent ℂ ((cycleTensorOfMPS hn A).component v) ↔ Kraus.IsInjective A := by
    intro v
    let q := cycleIncidentPairEquiv (D := D) hn v
    let f : Fin D × Fin D → Fin d → ℂ := fun p σ => A σ p.1 p.2
    have hf : (cycleTensorOfMPS hn A).component v ∘ q.symm = f := by
      funext p σ
      exact cycleTensorOfMPS_component_pair hn A v p σ
    let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] ((Fin D × Fin D) → ℂ) :=
      (LinearEquiv.curry ℂ ℂ (Fin D) (Fin D)).symm
    have hcomp :
        (⇑(e : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] ((Fin D × Fin D) → ℂ))) ∘ A = flip f := by
      funext i p
      rfl
    have h1 : LinearIndependent ℂ ((cycleTensorOfMPS hn A).component v) ↔
        LinearIndependent ℂ f := by
      rw [← hf]
      exact (linearIndependent_equiv
        (f := (cycleTensorOfMPS hn A).component v) q.symm).symm
    rw [h1, ← span_flip_eq_top_iff_linearIndependent,
      Kraus.IsInjective, ← Submodule.map_eq_top_iff (e := e), Submodule.map_span,
      ← Set.range_comp, hcomp]
  exact ⟨fun h => (key 0).1 (h 0), fun h v => (key v).2 h⟩

end GaugeVertexFormula

section GaugeConversion

variable [NeZero n]

end GaugeConversion

section ClosedChain

/-- **Fundamental Theorem for translation-invariant normal MPS on a closed
chain** (arXiv:1804.04964, Section 3, first corollary after the theorem
labelled `normal`, specialized to one site-independent tensor; strengthened
to the optimal system size of the alternative proof of its Section
`normal_alt`).

Two matrix tensors `A` and `B` on `n ≥ 2L + 1` sites, each `L`-block
injective — the matrix form of "blocking any `L` consecutive sites results
in an injective tensor" for a site-independent family — generating the same
closed-chain state at the single size `n`, are related by invertible matrices
`Z_v`, one per bond of the closed chain (`n + 1 ≡ 1`), with
`B = Z_v⁻¹ A Z_{v+1}` at every site.

The conclusion is the source corollary's per-bond gauge family.  The source
states the corollary for site-dependent families `{A_i}`, `{B_i}`; this
statement is its specialization to one repeated tensor, and the source's
translation-invariant corollary (lines 1624--1661, a single gauge `Z` with a
constant `λ`, `λ^n = 1`) is the follow-up refinement, not delivered here.

The system size is the optimal `n ≥ 2L + 1` of the source's alternative
proof (line 1623 and Section `normal_alt`, the corollary after Lemma 5),
rather than the `n ≥ 3L` of the Section-`normal` blocking route: the proof
delegates to the overlapping-window corollary
`fundamentalTheorem_normalMPS_of_overlap`.

Source: arXiv:1804.04964, Section 3, first corollary after the theorem
labelled `normal`, lines 1585--1631 of `Papers/1804.04964/paper_normal.tex`,
strengthened to `n ≥ 2L + 1` per line 1623 and Section `normal_alt`. -/
theorem fundamentalTheorem_normalMPS {n L d D : ℕ} [NeZero n] (hL : 0 < L)
    (hn : 2 * L + 1 ≤ n) (hD : 0 < D)
    (A B : MPSTensor d D) (hA : Kraus.IsNBlkInjective A L)
    (hB : Kraus.IsNBlkInjective B L)
    (hAB : ∀ σ : Fin n → Fin d, MPTensor.mpv A σ = MPTensor.mpv B σ) :
    ∃ Z : Fin n → GL (Fin D) ℂ, ∀ (v : Fin n) (i : Fin d),
      B i = ((Z v)⁻¹ : GL (Fin D) ℂ) * A i * (Z (v + 1) : GL (Fin D) ℂ) :=
  fundamentalTheorem_normalMPS_of_overlap hL hn hD A B hA hB hAB

/-- **Uniqueness clause of the Fundamental Theorem for translation-invariant
normal MPS on a closed chain** (arXiv:1804.04964, Section 3, first corollary
after the theorem labelled `normal`: the gauges `Z_i` are unique up to a
multiplicative constant).

Two families of per-bond gauges realizing the relation `B = Z_v⁻¹ A Z_{v+1}`
at every site of the closed chain of `n ≥ 2L + 1` sites are proportional by
a single constant.  At each bond the two gauges are proportional
(`gaugeFamily_bond_proportional`), and the relation itself pins the ratio of
consecutive constants against the nonzero tensor `B`, merging them into one.

The source's uniqueness clause carries no system-size constraint, and the
argument here needs none beyond the `n ≥ 2L + 1` of the existence clause
`fundamentalTheorem_normalMPS`: comparing the two gauge families along the
spanning length-`L` words gives `Z_v⁻¹ W Z_{v+L} = Z'⁻¹_v W Z'_{v+L}` for
every matrix `W`, hence `Z'_v = c_v Z_v` at one bond.  The chain is never cut
into the injective arcs that the existence clause blocks it into.  The
single-gauge form of the same clause is
`fundamentalTheorem_normalMPS_translationInvariant_gauge_unique`.

Source: arXiv:1804.04964, Section 3, first corollary after the theorem
labelled `normal`, lines 1585--1631 of
`Papers/1804.04964/paper_normal.tex`. -/
theorem fundamentalTheorem_normalMPS_gauge_unique {n L d D : ℕ} [NeZero n] (hL : 0 < L)
    (hn : 2 * L + 1 ≤ n) (hD : 0 < D) (A B : MPSTensor d D)
    (hA : Kraus.IsNBlkInjective A L)
    (hB : Kraus.IsNBlkInjective B L) (Z Z' : Fin n → GL (Fin D) ℂ)
    (hZ : ∀ (v : Fin n) (i : Fin d),
      B i = ((Z v)⁻¹ : GL (Fin D) ℂ) * A i * (Z (v + 1) : GL (Fin D) ℂ))
    (hZ' : ∀ (v : Fin n) (i : Fin d),
      B i = ((Z' v)⁻¹ : GL (Fin D) ℂ) * A i * (Z' (v + 1) : GL (Fin D) ℂ)) :
    ∃ c : ℂˣ, ∀ v : Fin n, (Z' v : Matrix (Fin D) (Fin D) ℂ) =
      (c : ℂ) • (Z v : Matrix (Fin D) (Fin D) ℂ) := by
  classical
  -- At every bond the two gauges are proportional.
  choose μ hμ using gaugeFamily_bond_proportional hA hZ hZ'
  -- The relation pins the ratio of consecutive constants against `B ≠ 0`.
  obtain ⟨i₀, hi₀⟩ := MPSTensor.exists_ne_zero_of_isNBlkInjective hL hD hB
  -- The inverse of a proportional gauge is inversely proportional.
  have hinv : ∀ v : Fin n,
      (((Z' v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) =
        ((((μ v)⁻¹ : ℂˣ) : ℂ)) •
          (((Z v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := by
    intro v
    refine (left_inv_eq_right_inv
      (a := ((Z' v : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ?_ ?_).symm
    · calc ((((μ v)⁻¹ : ℂˣ) : ℂ) •
            (((Z v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) *
            ((Z' v : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)
          = (((((μ v)⁻¹ : ℂˣ) : ℂ)) * ((μ v : ℂˣ) : ℂ)) •
              ((((Z v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
                ((Z v : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            rw [hμ v, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
              ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hstep : ∀ v : Fin n, μ (v + 1) = μ v := by
    intro v
    -- The two gauge relations force the scalar around site `v` to be `1`.
    have hBi : B i₀ = ((((μ v)⁻¹ * μ (v + 1) : ℂˣ)) : ℂ) • B i₀ := by
      calc B i₀
          = (((Z' v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i₀ *
              ((Z' (v + 1) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) := hZ' v i₀
        _ = (((((μ v)⁻¹ : ℂˣ) : ℂ)) •
              (((Z v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) * A i₀ *
              (((μ (v + 1) : ℂˣ) : ℂ) •
                ((Z (v + 1) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            rw [← hinv v, ← hμ (v + 1)]
        _ = ((((μ v)⁻¹ * μ (v + 1) : ℂˣ)) : ℂ) •
              ((((Z v)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * A i₀ *
                ((Z (v + 1) : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            rw [Units.val_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
        _ = ((((μ v)⁻¹ * μ (v + 1) : ℂˣ)) : ℂ) • B i₀ := by rw [← hZ v i₀]
    have hzero : (((((μ v)⁻¹ * μ (v + 1) : ℂˣ)) : ℂ) - 1) • B i₀ = 0 := by
      rw [sub_smul, one_smul, ← hBi, sub_self]
    rcases smul_eq_zero.mp hzero with h | h
    · exact (inv_mul_eq_one.mp (Units.val_eq_one.mp (sub_eq_zero.mp h))).symm
    · exact absurd h hi₀
  -- All the constants agree around the cycle.
  have hconst : ∀ v : Fin n, μ v = μ 0 := by
    intro v
    obtain ⟨k, hk⟩ := v
    induction k with
    | zero => exact congrArg μ (Fin.ext (by simp))
    | succ k IH =>
      have hk' : k < n := by omega
      have hsucc : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        have h1 : ((1 : Fin n) : ℕ) = 1 := val_one_of_two_le (by omega)
        rw [Fin.val_add_eq_ite, h1]
        change (if n ≤ k + 1 then k + 1 - n else k + 1) = k + 1
        split_ifs <;> omega
      rw [← hsucc, hstep ⟨k, hk'⟩, IH hk']
  exact ⟨μ 0, fun v => by rw [hμ v, hconst v]⟩

end ClosedChain

end PEPS
end TNLean

end CycleMPSFundamentalTheorem

section CycleMPSTranslationInvariant

/-!
## The single-gauge form of the Fundamental Theorem for translation-invariant normal MPS

This file delivers the translation-invariant corollary of the Fundamental
Theorem for normal PEPS on the closed chain (arXiv:1804.04964, Section 3, the
corollary for TI MPS, lines 1624--1661 of
`Papers/1804.04964/paper_normal.tex`): two matrix tensors `A, B`, each
`L`-block injective, generating the same closed-chain state on `n ≥ 3L`
sites, are related by a *single* invertible matrix `Z` and a constant `λ`
with `λ^n = 1` through `B^i = λ · Z⁻¹ A^i Z`
(`fundamentalTheorem_normalMPS_translationInvariant`).  The gauge `Z` is
unique up to a multiplicative constant; the uniqueness clause
(`fundamentalTheorem_normalMPS_translationInvariant_gauge_unique`) is
proved in `TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSOverlapGauge.lean`.

The derivation collapses the per-bond gauge family of the matrix-form
corollary (`fundamentalTheorem_normalMPS`).  The per-bond relation
`B^i = Z_v⁻¹ A^i Z_{v+1}`, iterated along a word, conjugates every word
product of `B` by the gauges at the two ends of the word
(`evalWord_eq_conj_of_gaugeFamily`).  Comparing the iterated relation at
starting sites `v` and `v + 1` over the spanning length-`L` word products of
`A` shows that the two conjugations agree on the full matrix algebra, so
consecutive gauges differ by a nonzero scalar
(`gaugeFamily_succ_proportional`): taking the identity pins the two bond
transports `Z_v⁻¹ Z_{v+L} = Z_{v+1}⁻¹ Z_{v+1+L}` to the same matrix, and the
centralizer of the full matrix algebra is the scalars.  The same-state
relation pins consecutive scalars against the nonzero tensor `B`, so a
single scalar `λ` relates all consecutive gauges; following the bonds once
around the closed chain returns to the starting bond, forcing `λ^n = 1`.

### References

* [Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, *Normal projected
  entangled pair states generating the same state*, arXiv:1804.04964,
  Section 3, the corollary for TI MPS, lines 1624--1661 of
  `Papers/1804.04964/paper_normal.tex`](https://arxiv.org/abs/1804.04964)
-/

open scoped Matrix
open scoped Fin.NatCast

namespace TNLean
namespace PEPS

/-! ### Collapsing the per-bond family -/

/-- **Consecutive per-bond gauges are proportional.**  For an `L`-block
injective tensor `A`, the per-bond relation `B^i = Z_v⁻¹ A^i Z_{v+1}` at
every site forces consecutive gauges to differ by a nonzero scalar:
iterating the relation along the spanning length-`L` words from the
starting sites `v` and `v + 1` shows that conjugation by `Z_v` and by
`Z_{v+1}` agree on the full matrix algebra — taking the identity pins the
two bond transports `Z_v⁻¹ Z_{v+L} = Z_{v+1}⁻¹ Z_{v+1+L}` to the same matrix —
and the centralizer of the full matrix algebra is the scalars.

Source: arXiv:1804.04964, Section 3, the corollary for TI MPS, lines
1624--1661 of `Papers/1804.04964/paper_normal.tex` — the collapse of the
per-bond gauges of the first corollary to a single gauge. -/
theorem gaugeFamily_succ_proportional {n L d D : ℕ} [NeZero n] {A B : MPSTensor d D}
    (hA : Kraus.IsNBlkInjective A L) {Z : Fin n → GL (Fin D) ℂ}
    (hZ : ∀ (v : Fin n) (i : Fin d),
      B i = ((Z v)⁻¹ : GL (Fin D) ℂ) * A i * (Z (v + 1) : GL (Fin D) ℂ)) (v : Fin n) :
    ∃ c : ℂˣ, (Z (v + 1) : Matrix (Fin D) (Fin D) ℂ) =
      (c : ℂ) • (Z v : Matrix (Fin D) (Fin D) ℂ) := by
  have hAspan : Submodule.span ℂ (Set.range fun σ : Fin L → Fin d =>
      Kraus.evalWord A (List.ofFn σ)) = ⊤ := hA
  -- The iterated relations at `v` and `v + 1` agree on the spanning word
  -- products, hence on every matrix.
  have hE : ∀ M : Matrix (Fin D) (Fin D) ℂ,
      ((Z v)⁻¹ : GL (Fin D) ℂ) * M * (Z (v + (L : Fin n)) : GL (Fin D) ℂ) =
        ((Z (v + 1))⁻¹ : GL (Fin D) ℂ) * M *
          (Z (v + 1 + (L : Fin n)) : GL (Fin D) ℂ) := by
    refine conj_eq_conj_of_span hAspan ?_
    rintro M ⟨σ, rfl⟩
    have h1 := evalWord_eq_conj_of_gaugeFamily hZ (List.ofFn σ) v
    have h2 := evalWord_eq_conj_of_gaugeFamily hZ (List.ofFn σ) (v + 1)
    rw [List.length_ofFn] at h1 h2
    exact h1.symm.trans h2
  exact gl_proportional_of_transport_eq (Z v) (Z (v + (L : Fin n))) (Z (v + 1))
    (Z (v + 1 + (L : Fin n))) hE

/-! ### The translation-invariant corollary -/

/-- **Fundamental Theorem for translation-invariant normal MPS, single-gauge
form** (arXiv:1804.04964, Section 3, the corollary for TI MPS; strengthened
to the optimal system size of the alternative proof of its Section
`normal_alt`).

Two matrix tensors `A` and `B` on `n ≥ 2L + 1` sites, each `L`-block
injective — the matrix form of "blocking `L` consecutive sites results in an
injective tensor" — generating the same closed-chain state at the single
size `n`, are related by one invertible matrix `Z` and a constant `λ` with
`λ^n = 1` through `B^i = λ · Z⁻¹ A^i Z` for every `i`.

The system size is the optimal `n ≥ 2L + 1` of the source's alternative
proof (line 1623 and Section `normal_alt`, the corollary after Lemma 5),
rather than the `n ≥ 3L` of the Section-`normal` blocking route: the proof
delegates to the overlapping-window corollary
`fundamentalTheorem_normalMPS_translationInvariant_of_overlap`.

Source: arXiv:1804.04964, Section 3, the corollary for TI MPS, lines
1624--1661 of `Papers/1804.04964/paper_normal.tex`, strengthened to
`n ≥ 2L + 1` per line 1623 and Section `normal_alt`. -/
theorem fundamentalTheorem_normalMPS_translationInvariant {n L d D : ℕ} [NeZero n]
    (hL : 0 < L) (hn : 2 * L + 1 ≤ n) (hD : 0 < D) (A B : MPSTensor d D)
    (hA : Kraus.IsNBlkInjective A L) (hB : Kraus.IsNBlkInjective B L)
    (hAB : ∀ σ : Fin n → Fin d, MPTensor.mpv A σ = MPTensor.mpv B σ) :
    ∃ (Z : GL (Fin D) ℂ) (lam : ℂ), lam ^ n = 1 ∧
      ∀ i : Fin d, B i = lam • ((Z⁻¹ : GL (Fin D) ℂ) * A i * (Z : GL (Fin D) ℂ)) :=
  fundamentalTheorem_normalMPS_translationInvariant_of_overlap hL hn hD A B hA hB hAB

end PEPS
end TNLean

end CycleMPSTranslationInvariant
