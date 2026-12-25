# The assertions of arXiv:1210.6613 against the library

Fernández-González, Schuch, Wolf, Cirac and Pérez-García, *Frustration free gapless Hamiltonians
for matrix product states* (`Papers/1210.6613/UncleHMPS.tex`, lines 1–2379), compared with the
signatures of TNLean and QICLean. Numbers in brackets are source lines. Lean names are given in
full.

**How far this was checked.** The source was read once in full, bibliography excepted. For the
entries called proved the signature was opened and its hypotheses compared with the source; nothing
was compiled for this comparison. For the entries called missing, names and docstrings of both
libraries were searched with several keywords, so an unusual name can have been overlooked. The
quoted results [257–278] and [370–385] were matched to library theorems but not compared clause by
clause. Four finite identities of Section 3 were checked numerically (floating point, small
chains); they are marked as such. "(s)" marks work estimated at a few hundred lines or fewer, "(m)"
up to about two thousand, "(l)" more; the estimates are untested. An entry can bundle the parts of
one numbered statement. The files under `FrustrationFree/` directories and the files of the lvv
paper do not cite this source and were not compared.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Not an assertion |
|---|---|---|---|---|---|
| Introduction and definitions [119–428] | 9 | 0 | 2 | 0 | 1 |
| The GHZ state, the state \(\ket{0\cdots0}\) and the XY model [431–758] | 1 | 0 | 11 | 2 | 1 |
| Form and ground space of the uncle Hamiltonian [761–1140, 1765–1981] | 11 | 1 | 4 | 0 | 0 |
| Gaplessness on finite rings [1145–1314] | 6 | 0 | 1 | 0 | 0 |
| Thermodynamic limit and the injective case [1317–1498, 1985–2375] | 0 | 0 | 10 | 0 | 2 |
| total | 27 | 1 | 28 | 2 | 4 |

## Conventions of the comparison

- The standing assumption "we will assume injective perturbations in the following" [1017–1018,
  1041–1042] is read as follows. Statements about one perturbation assume that its letters
  \(\begin{pmatrix}A_i&R_i\\L_i&B_i\end{pmatrix}\) span the full matrix algebra. Statements "for
  almost every \(P\)" assume that one such perturbation exists. The library asks for no more.
- "Almost every" is with respect to any additive Haar measure on the pairs of walls \((R,L)\). The
  diagonal parts \(P^A,P^B\) of the perturbation do not enter the uncle Hamiltonian [1019–1021], so
  this is the same as almost every \(P\).
- The standard form [271–274] supplies unital transfer maps and faithful fixed points of trace one
  for the dual maps. The library takes exactly these as hypotheses and derives the injectivity of
  \(A\) and \(B\), primitivity and the strict damping of the mixed transfer maps from the
  perturbation span.
- The uncle Hamiltonian is the limit of the parent Hamiltonians at a fixed ring length, in operator
  norm, as \(\varepsilon\to0\) through nonzero complex values; the real limit is also proved.
- Rings have length \(N\ge2\). At \(N=1\) a two-site window does not fit on the ring; this is a
  degenerate reading.
- "Gapless on finite rings" means: for every \(\varepsilon>0\), the Hamiltonian on \(6N+1\) sites
  has an eigenvalue in \((0,\varepsilon)\) for all large \(N\). This is the conclusion of the proof
  [1308–1311].

## Introduction and definitions

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 174–191 | matrix product states with periodic boundary | proved | `MPTensor.mpv` |
| 257–278 | standard form after blocking | proved | `MPSTensor.exists_isLeftCanonicalBNTPresentation_afterBlocking_pos_normalized`, as a basis of normal tensors; not compared clause by clause |
| 291–300 | span of a tensor and its projector | proved | `MPSTensor.groundSpace`, `MPSTensor.parentInteraction` |
| 314–319 | the projector is continuous at an injective tensor | proved | `ContinuousLinearMap.continuousAt_range_starProjection_of_injective`, `MPSTensor.continuousAt_map_groundSpace_starProjection_of_isNBlkInjective` |
| 320–323 | the same for block-diagonal families at a block-injective tensor | missing (s) | |
| 350–357 | the matrix product state lies in the kernel of each local term | proved | `MPSTensor.mpv_mem_chainGroundSpace` |
| 370–376 | ground space of the parent Hamiltonian spanned by the blocks; gap | proved | `MPSTensor.ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop`, `MPSTensor.exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop` |
| 378–385 | the same with \(k+1\) sites when \(k\) sites are injective | proved | the same two theorems, range \(S+1\) |
| 399–404 | generic perturbations of a block-injective tensor make the parent Hamiltonian jump | missing (s) | |
| 409–419 | the uncle Hamiltonian as a limit | proved | `MPSTensor.uncleInteraction` with the limit theorems below |
| 420–422 | for an injective tensor the uncle Hamiltonian is the parent Hamiltonian | proved | `MPSTensor.continuousAt_toMatrix'_parentInteraction_of_isNBlkInjective` |
| 119–157 | abstract and outline | not an assertion | |

## The GHZ state, the state \(\ket{0\cdots0}\) and the XY model

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 434–455 | the GHZ tensor; its parent Hamiltonian is the Ising model | proved | `MPSTensor.ghz_parentInteraction_two_eq_sub_kets`, `MPSTensor.isingTwoSite_shift_eq_parentInteraction`, `MPSTensor.isingHamiltonian_groundSpace_eq` |
| 459–524 | the three-site uncle Hamiltonian of the GHZ state, independent of \(P\) when \(b_0+b_1\ne0\), \(c_0+c_1\ne0\) | missing (m) | the two-site theorem does not apply: for \(d=2\) its local term is zero |
| 529–552 | frustration freeness; ground spaces on open and on periodic chains | missing (m) | periodic kernel of dimension 2 checked numerically for \(N=5,6,7\) |
| 558–583 | the GHZ uncle Hamiltonian has an eigenvalue \(O(1/N)\) on \(2N+3\) sites | missing (m) | |
| 573–575 | the terms violated by \(\ket{\phi_N}\) | wrong | index slip, see below |
| 585–598 | momentum states of energy \(\Theta(k^2/N^2)\) | missing (s) | not checked |
| 632–666 | the uncle Hamiltonian of \(\ket{0\cdots0}\); open and periodic ground spaces; collapse in the limit | missing (m) | periodic kernel of dimension 2 checked numerically for \(N=5,6,7\) |
| 668–679 | its low-energy states | missing (s) | |
| 702–709 | the GHZ uncle term in Pauli operators | missing (s) | identity checked numerically |
| 710–713 | footnote: equivalence with the construction of Wolf et al. at \(\varepsilon=\sqrt g\) | missing (s) | not checked |
| 714–723 | duality to the XY model | missing (m) | |
| 724–726, 755–758 | the XY point is gapless with continuous spectrum | missing (l) | |
| 733–747 | \(\tfrac12h'\le\tfrac12(\tilde h'_{12}+\tilde h'_{23})\le h'\) and the eigenvalue comparison | wrong | the constant is \(\tfrac14\), see below |
| 750–754 | \(\tilde h'\) in Pauli operators | missing (s) | identity checked numerically |
| 600–610 | why a trial state does not give a dense spectrum | not an assertion | |

## Form and ground space of the uncle Hamiltonian

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 780–796 | the parent Hamiltonian of \(A\oplus B\) has the ground space spanned by \(\ket{M(A)},\ket{M(B)}\) | proved | `MPSTensor.ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop` with two blocks |
| 802–827 | injectivity, its coefficient form and a left inverse | proved | `Kraus.IsInjective.exists_rightInverse` (the source's "left inverse" is this map) |
| 828–857 | the same for the four blocks of \(\begin{pmatrix}A&R\\L&B\end{pmatrix}\) | missing (s) | the proofs use only a coefficient vector with \(\sum_ic_iT_i=I\) |
| 891–901 | the span is invariant under every invertible map of the virtual matrices | narrower (s) | `MPSTensor.groundSpace_twoBlockVirtualScale_one`: only the scaling of the off-diagonal blocks |
| 912–957 | the uncle Hamiltonian exists and its term is \(\Pi[U]\) when \(U\) is injective | proved | `MPSTensor.tendsto_toMatrix'_parentInteraction_twoBlockPerturbation`, `MPSTensor.tendsto_hamiltonian_parentRingInteraction_twoBlockPerturbation`, `MPSTensor.tendsto_hamiltonian_parentRingInteraction_twoBlockPerturbation_real`; wider: \(A\oplus B\) need not be block-injective |
| 963–971 | injective perturbations | proved | `MPSTensor.uncleBoundaryLetter` with `Kraus.IsInjective` |
| 973–1015 | an injective perturbation gives an injective uncle tensor | proved | `MPSTensor.isInjective_uncleTensor_of_isInjective_perturbation` |
| 1017–1018 | perturbations are generically injective when \(d\ge D^2\) | missing (s) | |
| 1019–1021 | the uncle Hamiltonian depends only on \(R\) and \(L\) | proved | the limit theorems above, with arbitrary diagonal parts |
| 1022–1036 | footnote: three-site uncle Hamiltonians, and the ground space under injectivity of \(U\) alone | missing (m) | |
| 1043–1049 | the ground space of the uncle Hamiltonian is spanned by \(\ket{M(A)},\ket{M(B)}\) | proved | `MPSTensor.ker_hamiltonian_uncleInteraction_eq_span_mpv` |
| 1052–1065 | frustration freeness; the parent ground space lies in the uncle ground space | proved | `MPSTensor.span_mpv_le_ker_hamiltonian_uncleInteraction`, `MPSTensor.posSemidef_hamiltonian_uncleInteraction`, `MPSTensor.hamiltonian_uncleInteraction_apply_eq_zero_iff` |
| 1076–1096, 1768–1939 | intersection property | proved | `MPSTensor.uncleBoundarySpace_intersection` |
| 1100–1111 | the ground space on an open chain of \(n\) sites is \(S_n\) | missing (s) | only inside the periodic proof, `MPSTensor.mem_uncleBoundarySpace_of_cyclic_windows` |
| 1117–1127, 1943–1981 | closure property | proved | `MPSTensor.uncleBoundarySpace_inf_cyclicTranslate` |
| 1924–1937 | the \(n\)-site boundary tensor is injective | proved | `MPSTensor.uncleBoundary_span_eq_top_succ` |

## Gaplessness on finite rings

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1154–1156, 1302–1313 | the uncle Hamiltonian is gapless for almost every \(P\) | proved | `MPSTensor.hamiltonian_uncleInteraction_ae_eventually_exists_pos_eigenvalue_lt` |
| 1161–1169 | powers of the transfer map of an injective block converge exponentially | proved | `MPSTensor.uncleTransfer_pow_sub_projection_bound` |
| 1175–1190 | distinct blocks have mixed transfer maps of spectral radius below one | proved | `MPTensor.IsNormalTensor.mixedMapSpectralRadius_lt_one_iff`; also `MPSTensor.uncleBoundaryLetter_mixedMapSpectralRadius_lt_one` |
| 1199–1275 | (1) \(\|\phi_N\|^2=\Theta(N^2)\) for almost every \(R,L\) | proved | `MPSTensor.uncleTwoWallTrialSource_ae_quadratic_norm_growth`, `MPSTensor.uncleWallNormSlope_pair_ae_pos` |
| 1267–1269 | footnote: if \(E^A_B=0\), then \(C_R\ne0\) for every injective perturbation | missing (s) | `MPSTensor.uncleWallNormSlope_pos_of_seed_eq_zero` assumes \(\sum_iR_iB_i^*=0\), a different condition; whether it implies the footnote is not checked |
| 1278–1288 | (2) overlaps with \(\ket{M(A)},\ket{M(B)}\) are \(O(e^{-N})\) | proved | `MPSTensor.norm_inner_mpvState_left_uncleTwoWallTrialSource_le_geometric`, `MPSTensor.norm_inner_mpvState_right_uncleTwoWallTrialSource_le_geometric` |
| 1291–1296 | (3) the energy is \(O(N)\) | proved | `MPSTensor.re_inner_hamiltonian_uncleInteraction_trial_le_mul` |

The spectral step of the proof [1308–1311] is `LinearMap.IsPositive.exists_pos_eigenvalue_lt_of_rayleigh`
and `LinearMap.IsPositive.exists_pos_eigenvalue_lt_of_projection_bound` in QICLean.

## Thermodynamic limit and the injective case

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1327–1331, 2029–2065 | the representation space of \(\omega_A\); the uncle Hamiltonian is essentially self-adjoint on it | missing (l) | |
| 2080–2087 | spectral values are detected by sequences of finitely supported vectors | missing (m) | |
| 1346–1356, 2338–2375 | gapless in the thermodynamic limit | missing (l) | |
| 1365–1371, 2075–2179 | sums of spectral values are spectral values | missing (l) | |
| 1375–1382 | the spectrum in the thermodynamic limit is \([0,\infty)\) | missing (l) | |
| 1398–1405 | the embeddings into finite rings are isometric up to \(O(e^{-N})\) | missing (m) | |
| 1416–1418, 2191–2267 | the spectra on finite rings become dense in \([0,\infty)\) | missing (l) | |
| 2236–2254 | an approximate eigenvector gives an eigenvalue within \(\delta\) | missing (s) | |
| 1439–1457 | injective tensors written with two equal blocks: ground space, gaplessness, spectrum | missing (l) | |
| 1461–1498 | momentum states in the injective case | missing (m) | sketched in the source |
| 1992–1998, 2295–2330 | the GNS construction and the spectral theorem, quoted | not an assertion | |
| 1501–1503 | conclusions | not an assertion | |

## Headline results

The two-block theorems of Section 4 are formalized with the source's hypotheses: the form of the
uncle Hamiltonian, in a wider version that needs only injectivity of \(U\); its periodic ground
space; and its gaplessness on finite rings for almost every perturbation. The thermodynamic limit,
the injective case and the worked examples of Section 3 are not formalized.

## Narrower

- [891–901] Only the scaling of the off-diagonal blocks is proved to preserve the span. The general
  statement for an invertible map \(\mathcal L\) follows from
  \(\operatorname{tr}(\mathcal L(T_i)X)=\operatorname{tr}(T_i\mathcal L^{\top}(X))\) with
  \(\mathcal L^\top\) invertible. The library uses only the special case.

## Source errors

No note records these.

- [739–747] The inequality \(\tfrac12h'\le\tfrac12(\tilde h'_{12}+\tilde h'_{23})\) is false. On
  three qubits the least eigenvalue of \(\tfrac12(\tilde h'_{12}+\tilde h'_{23})-\tfrac12h'\) is
  \(-\tfrac14\); the best constant is \(\tfrac14\) (checked numerically). The comparison reads
  \(\tfrac14\lambda_i\le\tilde\lambda_i\le\lambda_i\). The conclusion about the spectrum is
  unaffected.
- [573–575] The terms violated by \(\ket{\phi_N}\) are \(h'_{-N-1,-N,-N+1}\), \(h'_{-1,0,1}\) and
  \(h'_{N-1,N,N+1}\), not \(h'_{-1,0,1}\), \(h'_{N,N+1,-N-1}\), \(h'_{N+1,-N-1,-N}\) (checked
  numerically for \(N=3\)). The energy is still \(2N=O(N)\). The analogous list [1292–1293] was not
  checked.
- [646] \(\ket W\) contains \(\ket{001}\) twice; one of them is \(\ket{100}\).
- [524] "The parent Hamiltonian \(W'\)" means the uncle Hamiltonian \(H'\).
- [410] \(P\in\mathcal M_D\) is a tensor, a family of \(D\times D\) matrices.
- [965] The notation is that of the form theorem [912], not of the parent ground-space theorem.
- [1183–1188] The display has a strict inequality where Cauchy–Schwarz gives \(\le\); strictness is
  argued only in the remark after it. The conclusion is true.
- [1237] \(\rho(E^A_B)=\rho(E^B_A)\le1\) has to read \(<1\) for the error bound.
- [1264–1266] The witness "an \(R\) with \(\Pi_R\Pi_A=0\)" uses undefined notation. The library's
  witness needs \(d>b^2\), which an injective perturbation supplies. Whether \(C_R\) can vanish
  identically when \(d\le b^2\) was not checked.
- [1449–1450] "\((A\ R)\) is injective" is not defined; it presumably means the tensor
  \(\begin{pmatrix}A&R\\R&A\end{pmatrix}\). This is uncertain.
- [2100] \(\|H'_\omega\varphi_{c,k}-\varphi_{c,k}\|\) lacks the factor \(c\).
- [2250] The strict inequality has to read \(\ge\); the argument is unaffected.

## Blueprint entries marked `\leanok` against a narrower statement

None was found. Each entry of `blueprint/src/chapter/ch13_parent_hamiltonian_uncle*.tex` and
`ch15_examples_parent_hamiltonians.tex` that cites this paper states its own restriction. Two state
only part of a source lemma and say so: `lem:uncle_local_projector_continuity` covers the injective
half of [314–323], and `lem:uncle_virtual_rescaling` covers one map of [891–901]. The chapter
introduction of `ch13_parent_hamiltonian_uncle.tex` names both source lemmas as binding.

## Notes marked resolved whose assertion is still narrower

None was found. No note in `docs/paper-gaps/` concerns this paper.
`rmp_example_parent_hamiltonian_scope.tex` (resolved) cites [432–455] for the Ising form, which is
proved. `cpgsv21_short_range_parent_gap.tex` (resolved) cites [378–385] for the interaction length,
which is proved.

## Next

- Prove the span invariance [891–901] for every invertible map (s), and the block-injective
  continuity [320–323] with the jump [399–404] (s).
- Formalize the GHZ and \(\ket{0\cdots0}\) examples [459–679] with the three-site uncle terms (m),
  and the Pauli identities [702–709, 750–754] with the constant \(\tfrac14\) of [739–747] (s).
- Formalize the footnote [1022–1036]: ground space when only \(U\) is injective (m).
- Formalize the open-chain ground space [1100–1111] as a statement (s).
- Thermodynamic limit [1317–1418, 1985–2375] (l) and the injective case [1422–1498] (l).
- The GHZ files name the authors as "Fernández-González, Wolf, Sanz, Pérez-García":
  `TNLean/MPS/Examples/GHZ/GHZParentHamiltonian.lean` line 19 and
  `TNLean/MPS/Examples/GHZ/GHZIsingHamiltonian.lean` lines 28 and 88. The authors are
  Fernández-González, Schuch, Wolf, Cirac and Pérez-García.
- Consider a short note recording the source errors [739–747] and [573–575].
