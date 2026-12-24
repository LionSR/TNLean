# The frustration-free two-dimensional area law by the short route

Source: `docs/audits/2026-11-18_finite_range_frustration_free_area_law.tex`, cited below as *the
note*, with its equation labels. The note specializes Theorem 1.1 of OpenAI, *A two-dimensional
area law from a global spectral gap* (September 24, 2026, revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`) to frustration-free, finite-range, gapped
Hamiltonians, and replaces the time-filtered constraints and Poisson clocks of Proposition 10.2 by
an exact sweep of local filters.

## Statement

For `Λ ⊂ ℤ²` finite, `h : PlaneInteraction Λ q R`, `J, Δ > 0` and `Ω : StateSpace Λ q`, the model
`eq:model` is

```
0 ≤ h_X ≤ J·1,    h_X Ω = 0,    ‖Ω‖ = 1,    Δ (1 - |Ω⟩⟨Ω|) ≤ ∑_X h_X,
```

which is `ManyBody.IsFrustrationFreeGapped`. The goal `eq:goal` is

```
S_Ω(A) ≤ C(q, R, J, Δ) |∂_Λ A|   for every Λ, h, Ω, A,
```

with `C` chosen before `Λ, h, Ω, A`. It is proved, with no further hypothesis, as
`TNLean.PEPS.AreaLaw.FrustrationFree.frustrationFreeAreaLaw` in
`TNLean/PEPS/AreaLaw/FrustrationFreeAreaLaw.lean`. The corollary
`frustrationFreeAreaLaw_of_uniformAreaLaw` in the same file derives the same statement from the
general theorem and checks it against that theorem.

## Proof

1. **Sweep contraction, `eq:sweep`** (QICLean, `ManyBody/Hamiltonian/FrustrationFreeSweep.lean`
   over `Analysis/Projection/SweepContraction.lean`). The sweep is the ordered product of the
   factors `1 - Π_X`, where `Π_X` is the orthogonal projection onto the range of `h_X`. Its
   `t`-th power contracts the complement of `Ω` by `θ^t`, by the detectability lemma.
2. **Exact light cone, `eq:cone`** (same file). A proper colouring of the overlap graph of the
   supports orders the terms. Within one colour the factors commute, and factors that miss the
   support of an operator fix the state, so a power of the sweep acts on a locally perturbed
   ground vector as an operator supported on a neighbourhood
   (`exists_sweepOp_pow_lightCone`).
3. **Amplification** (`frustrationFreeAmplificationBound`). The typical projections and restoring
   estimates of the general proof, the time `t = ⌈(log M₀ + K log n)/|log θ|⌉`, steps 1 and 2 and
   the polar correction give the amplification with radius `r ≤ C n^{1-ε}`.
4. **Assembly.** The sublinear collar bound (Proposition 9.6, `sublinearCollarBound_real`), which
   holds for every gapped instance, the amplification, and the cancellation of tile entropies
   between two families (Proposition 11.2, `twoFamilyDecomposition`). The proof does not use the
   time-filtered `amplificationBound` of the general theorem.

## Differences from the note

* Steps 1 and 2 use the range projections of the terms in place of `(1 - h_i/J)^{1/2}`; see
  <https://sirui-lu.com/QICLean/paper-gaps/oai26_frustrationfree_sweep_range_projections.pdf>. No
  hypothesis is added to `eq:model` and the constant `θ` is the note's.
* The note also observes, in `eq:identity`, that the scanner of Proposition 9.2 can run on
  `k_i = h_i/J` directly. This is not formalized. It would shorten the proof of the collar bound
  and is not needed for `eq:goal`.
