# Open Problems

This file lists open problems on tensor networks and quantum many-body systems
that are stated in the sources kept under `Papers/`, together with what the
library proves about each. It is meant as an entry point for contributors: a
problem listed as open has no proof in the library, and, as far as the status
column records, none in the literature.

Problems on quantum channels, entanglement and distillability are kept in the
companion file of QICLean, `docs/open_problems.md` there, because their
statements use no tensor-network notion.

## How to read the status column

Statuses were last reviewed on 19 December 2026.

- **Open**: no proof or refutation is known to the maintainers.
- **Announced**: a proof or refutation has been made public and has not been
  checked here. The entry names the announcement.
- **Proved in the library**: a Lean proof is part of TNLean or QICLean. The
  entry names the declaration.

A status other than "proved in the library" is a report about the literature,
not a mathematical claim of this repository. Correct an entry by a pull
request that cites the source.

## How to contribute

- A question such as "which is the optimal bound" has no single formal
  statement. A contribution states the bound it proves, with the source
  passage in the docstring, and proves it.
- A conjecture with a sharp statement is stated once as a proposition, and
  settled by a proof of the proposition or of its negation. Statements follow
  the faithfulness rule of `CLAUDE.md`: no hypothesis absent from the source.
- A result that rests on a finite computation is accepted when the kernel
  checks the computation: exact rational or algebraic data, checked by
  `decide`, `norm_num` or a verified checker, with no `native_decide`.

## Questions of Cirac, Garre-Rubio and Pérez-García

Source: J. I. Cirac, J. Garre-Rubio, D. Pérez-García, *Mathematical open
problems in Projected Entangled Pair States*, arXiv:1903.09439. Line numbers
refer to `Papers/1903.09439/FinalversionOP.tex`. The questions are not
numbered in the source; the numbers below follow their order of appearance.

| No. | Source lines | Question | Status |
|---|---|---|---|
| 1 | 879–881 | "Which are the minimal requirements on $\mathcal{A}$ and the minimal size of $\mathcal{R}$ under which one can guarantee that the given PEPS is the unique ground state of $H$ and in addition $H$ is gapped?" | Open. |
| 2 | 925–927 | "Which is the optimal upper bound for the primitivity index of a primitive quantum channel $T$ acting on $\mathcal{M}_{D\times D}$?" | The maximum at $D=2$ is three. Higher dimensions remain open here. See [Quantum Wielandt bounds](#quantum-wielandt-bounds). |
| 3 | 944–946 | "Which is the optimal upper bound for the injectivity index of a normal MPS in terms of its bond dimension?" | The maximum at $D=2$ is three. The library proves the leading term $D^2$ in general. See [Quantum Wielandt bounds](#quantum-wielandt-bounds). |
| 4 | 954–956 | "Which is the optimal upper bound for the injectivity index of a normal PEPS in terms of its bond dimension?" | Open. |
| 5 | 967–969 | "Give an explicit (computable and if possible polynomial) function $f(D)$ which is an upper bound for the injectivity index of a normal PEPS." | Open. |
| 6 | 980–984, 1022–1024 | Conjecture: "The gap of the parent Hamiltonian of a PEPS corresponds exactly to the possibility of writing the boundary states as Gibbs states of 1D short range Hamiltonians $\rho=e^{-\beta H}$, with $H=\sum_{i,j}h_{i,j}$, $\|h_{i,j}\|\le Je^{-\alpha\|i-j\|}$, where $h_{i,j}$ acts non-trivially only on spins $i$ and $j$." Question: "Is Conjecture … true?" | Open. The source does not fix the quantifiers; see [The bulk–boundary conjecture](#the-bulkboundary-conjecture). |
| 7 | 1156–1158 | "Does there exist a global approximation result in 2D only under the spectral gap assumption?" | Proved in the library on open square grids; see [Area law and approximation in two dimensions](#area-law-and-approximation-in-two-dimensions). |
| 8 | 1160–1162 | "Can the function $f(L)$ be taken polynomial in $L$?" | As for question 7. |
| 9 | 1164–1166 | "Does there exist a local approximation result in 2D? Is this possible assuming only the spectral gap assumption? Can $g(\epsilon)$ be taken polynomial in $\frac{1}{\epsilon}$?" | Open. |
| 10 | 1222–1224 | "What is the relation between two tensors $\mathcal{A}$ and $\mathcal{B}$ that define the same PEPS, i.e. $\ket{\Psi_\mathcal{A}}=\ket{\Psi_\mathcal{B}}$, on a torus $L\times L$ for all possible sizes $L$?" | Open in general. The library proves fundamental theorems for the families under `TNLean/PEPS/FundamentalTheorem/`. |
| 11 | 1253–1255 | "Give a Fundamental Theorem in 2D (and higher dimensions) for the largest possible family of PEPS." | As for question 10. |
| 12 | 1259–1263 | "Given $\mathcal{A}$ and $\mathcal{B}$ such that there exists an $\epsilon>0$ and a system size $L_0$ such that for all $L\ge L_0$ $\|\ket{\Psi_{\mathcal{A}}}-\ket{\Psi_{\mathcal{B}}}\|_2\le\epsilon$, is there a local relation between both tensors?" | Open. |
| 13 | 1272–1274 | "Can one write the Rademacher complexity or the Vapnik-Chervonenkis (VC)-dimension for such ML algorithms as a function of the bond dimension?" | Outside the scope of the library. |
| 14 | 1280–1282 | "Which is the exact complexity class for 2D PEPS zero-testing?" | Open. The library has no complexity classes. |
| 15 | 1286–1288 | "Is there a low-depth noisy quantum circuit that maps the quantum double phase associated to a finite group $G$ to the one associated to a normal subgroup $H$?" | Open. |
| 16 | 1293–1295 | "Which is the exact relation between PEPS and QCA in 2D and higher dimensions?" | Open. |

### Quantum Wielandt bounds

Questions 2 and 3, and the two conjectures of Pérez-García, Verstraete, Wolf
and Cirac, quant-ph/0608197, Appendix A
(`Papers/quant-ph_0608197/MPSarchive.tex`, lines 2103–2111):

> Conjecture 1. There exists a function $f(D)$ such that for any sequence of
> $D\times D$ matrices $A_i$ verifying C1 for some $L_0$, $L_0$ can be taken
> $f(D)$.
>
> Conjecture 2. $f(D)\sim O(D^2)$.

For $D\ge2$ the [projected dimension argument](../TNLean/MPS/Transfer/Primitivity/Growth/Quadratic.lean)
proves both conjectures over any field with $f(D)=D^2-1$. It uses the
persistent heads from QICLean's proof of Shitov's $D^2+2D-3$ bound
(*Annales Henri Poincaré* 2026, doi:10.1007/s00023-026-01728-6).
At the first deterministic depth $h$ the number $p$ of heads is larger
than $h$. Their column quotients start with $p$ independent dimension
counts and have combined capacity at most $D^2$. Counting these dimensions
along the transitions gives $h+D^2-p\le D^2-1$.

Let $i(D)$ denote the worst positive injectivity index of a normal family,
and $p(D)$ the worst primitivity index of a trace-preserving completely
positive map that sends every nonzero positive semidefinite input to a
positive definite output at a common positive power.

**Proved in TNLean** for $D\ge2$,

$$
 D(D-1)+1\le p(D)\le i(D)\le D^2-1,\qquad p(2)=i(2)=3.
$$

The [companion pair](../TNLean/MPS/Examples/Wielandt/CompanionMatrix.lean)
has $B=S+|1\rangle\langle D-1|$ with $S$ the cyclic shift in zero-based
coordinates, and $A=|0\rangle\langle D-1|B^D$. At length $D(D-1)$ the input
$B^{-D}e_0$ cannot reach the final coordinate. At the next length the
words span the whole matrix algebra. Both indices survive a common
nonzero scaling and similarity, so a trace-preserving two-operator family
attains both lower bounds. See
[CompanionChannel](../TNLean/MPS/Examples/Wielandt/CompanionChannel.lean)
for the channel result and both qubit maxima. The [qubit upper bound](../TNLean/MPS/Transfer/Primitivity/QubitBound.lean)
uses an invertible linear combination and holds for any alphabet.

The [rank-dependent bound](../TNLean/MPS/Transfer/Primitivity/Growth/Channel.lean)
is $q\le i\le D+(D-1)R$ whenever the one-letter span contains a
non-nilpotent matrix of rank $R$. With $R$ fixed it is linear.
A [trace-preserving example](../TNLean/MPS/Examples/Wielandt/RenewalChannel.lean)
attains both indices at $2D-1$ for $R=1$.

There is also an [exact trace test](../TNLean/MPS/Examples/Wielandt/RenewalClassification.lean)
for any binary family $(X,Y)$ with $X$ nilpotent and $Y$ rank one.
Write $T=\{1\le r\le D:\operatorname{tr}(X^{r-1}Y)\ne0\}$. Normality
is equivalent to $D\in T$ and $\gcd T=1$. In this case
$q=i=2D-1+c(T)$, with $c(T)$ the least nonnegative threshold from which
every integer is a sum of elements of $T$. For $D\ge2$, the maximum
is $D(D-1)+1$, attained precisely for $T=\{D-1,D\}$.

This sharpens two comparisons in the sources.

- The [cyclic example](../TNLean/MPS/Examples/Wielandt/CyclicIndex.lean)
  proposed as a worst case in quant-ph/0608197, lines 2098–2101, has
  index exactly $D(D-1)$ in all dimensions $D\ge2$. The order is sharp.
  The companion pair exceeds this value by one.
- The bound $2(D-1)^2$ quoted in arXiv:1903.09439, line 929, is for
  trace-preserving **Schwarz** maps in the cited arXiv:1807.06872.
  The unrestricted qubit maximum violates that formula. See the
  [note on the Schwarz hypothesis](paper-gaps/cgp19_primitivity_schwarz.tex).
  The classical lower bound $D^2-2D+2$ is smaller by $D-1$.

The exact values for $D\ge3$ remain open in the library. In particular
$7\le p(3)\le i(3)\le8$.

### The W state

For the periodic translation-invariant W state of quant-ph/0608197, lines
655–657, the least bond dimension satisfies
$D_W(N)=\sqrt N+O_\varepsilon(N^{1/4+\varepsilon})$ for every $\varepsilon>0$.
The leading constant is one. The proof uses the trace obstruction in
[WStateQuadraticBound](../TNLean/MPS/Examples/PVBS/WStateQuadraticBound.lean) and
a zero-one construction in [WStateAsymptotics](../TNLean/MPS/Examples/Dicke/WStateAsymptotics.lean).
See also the [mixed-powers proof and clock construction](new-results/periodic-bond/README.md).
With commuting matrices the minimum is exactly $N$
(`MPSTensor.exists_commuting_isPeriodicWState_iff`).

The exact unrestricted minimum for general $N$ remains open. Is the excess
above $\lceil\sqrt N\rceil$ bounded? On perfect squares it is at most two.
For Dicke states of weight $0<k<N$, the bounds in
[DickeConstruction](../TNLean/MPS/Examples/Dicke/DickeConstruction.lean)
determine the growth order for fixed $k$ or fixed $N-k$. What is the
optimal scaling at fixed positive filling fraction?

### The bulk–boundary conjecture

The conjecture of question 6 is stated in words. It does not say for which
tensors, which regions and which normalization of the boundary state the
correspondence is claimed, nor whether $\beta$, $J$ and $\alpha$ are uniform
in the region. A formal statement therefore requires choices that the source
does not make, and none is fixed here. The chapters of the blueprint on
boundary Hamiltonians of regular PEPS record what the library proves in this
direction.

### Area law and approximation in two dimensions

The source calls the bound $S_A\le c\,|\partial A|$ for ground states of
gapped local Hamiltonians the Area Law Conjecture (line 497). In two
dimensions the library proves it for finite-range Hamiltonians on finite
domains of the square lattice with a unique ground state and a gap of the
full Hamiltonian (`TNLean.PEPS.AreaLaw.uniformAreaLaw`,
`TNLean/PEPS/AreaLaw/AreaLawTheorem.lean`),
and proves the polynomial approximation by projected entangled pair states on
open square grids (`TNLean.PEPS.Approximation.polynomialPEPSApproximation`,
`TNLean/PEPS/Approximation/PolynomialPEPSTheorem.lean`). Both follow
manuscripts released in the `openai/math` collection on 24 September 2026.

Open in this direction:

- the approximation statement on the torus, with translation-invariant
  tensors, or for a degenerate ground space;
- question 9, the approximation of local properties;
- the area law in dimension three and higher;
- an area law from exponential decay of correlations alone in two dimensions;
- an accepted solution of the Mathlib-only statement of the two-dimensional
  area law under `verification/area-law-2d/`.

## Spectral gaps of specific models

| Problem | Reference | Status |
|---|---|---|
| Uniform gap of the spin-$1$ Heisenberg chain (Haldane) | F. D. M. Haldane, *Phys. Lett. A* 93 (1983) 464 | Announced on even periodic rings (`openai/math`, 24 September 2026); re-derived with sharper constants in arXiv:2611.11049. Not in the library. Open for higher integer spin, for odd rings and for open chains without a boundary field. |
| Gap of the spin-$2$ AKLT model on the square lattice | arXiv:1903.09439, line 976 | Announced in November 2026 without a constant of physical size; not checked here. |
| Gap of the spin-$2$ AKLT model on the kagome lattice and on the diamond lattice | W. Guo, N. Pomata, T.-C. Wei, arXiv:2010.03137 | Open. |
| Exact gap of the multi-species product vacua with boundary states | S. Bachmann, B. Nachtergaele, arXiv:1112.4097 | Refuted on open chains and proved on periodic rings in the thermodynamic limit, in the library (`TNLean/MPS/Examples/PVBS/`). |
| Gap of the coloured Motzkin chains for every area weight $t<1$ | arXiv:2612.00117 | Proof announced. |

The gaps of the AKLT models on the hexagonal lattice and on decorated
lattices were proved by reduction to a finite-size criterion checked in
floating-point arithmetic (arXiv:1910.11810, arXiv:1911.01410,
arXiv:2010.03137). No proof of these gaps with a kernel-checked finite part
is known to the maintainers.

## Further problems on quantum many-body systems

QICLean provides finite systems of sites, interactions, ground spaces, gaps
and entropies of regions under `QICLean/ManyBody/`. None of the following
statements is in either library.

| Problem | Reference | Status |
|---|---|---|
| Néel order in the ground state of the spin-$\tfrac12$ Heisenberg antiferromagnet on the square lattice | arXiv:2611.03241 | Proof announced, resting on an exact dual certificate of a semidefinite program and certified variational energies. |
| Spontaneous magnetization of the quantum Heisenberg ferromagnet in dimension $d\ge3$ at low temperature | `openai/math`, manuscript of 24 September 2026 | Proof announced. |
| Area law for the Rényi entropies of order $\alpha<1$ of gapped ground states in dimension $d\ge2$ | arXiv:2610.15199 | Refutation announced. |
| Stability of the gap of a gapped local Hamiltonian with a unique ground state under small local perturbations, without frustration-freeness | arXiv:2611.06528 | Counterexamples announced in every dimension. |
| Decay of the conditional mutual information of Gibbs states at every temperature | arXiv:2612.29166 | Proof announced. |
| Gap of the Heisenberg chain of integer spin $S\ge2$ | F. D. M. Haldane, *Phys. Lett. A* 93 (1983) 464 | Open. |

## Noninvertible symmetries on tensor product sites

| Problem | Reference | Status |
|---|---|---|
| Weak integrality: operators on tensor product sites that fuse up to quantum cellular automata have integral squared dimensions $d_a^2$ | arXiv:2602.12053, introduction | Proved in the library for matrix product operators that fuse up to matrix product unitaries and are closed under adjoints (`MPOTensor.IsMPOFusionUpToQCA.exists_nat_eq_sq_perronFrobeniusDim`). Open for symmetry operators that are not translation-invariant matrix product operators. |
| All fusion channels of a product of two symmetry operators have the same index | arXiv:2602.12053, introduction | Proved in the library in the same setting (`MPOTensor.IsMPOFusionUpToQCA.index_mul`). |
| Every fusion channel of two topological injective matrix product operators has fusion and splitting tensors with the broken and the two-sided zipper conditions, after blocking | arXiv:2602.12053, outlook | Open. The two results above do not use it. |

## Problems suited to a finite certificate

Each of the following reduces to a finite computation that the kernel can
check once the data are exact.

1. Determine $i(3)$ and $p(3)$, or sharpen the bounds for higher dimensions.
2. The least bond dimension of a translation-invariant representation of the
   W state on $N\le8$ sites.
3. The AKLT gaps on the hexagonal and decorated lattices from exact rational
   data: a positive semidefinite certificate for $H^2\ge\gamma H$ on the
   finite patch, composed with a proved finite-size criterion.
4. Lower bounds on the injectivity index of explicit normal PEPS tensors of
   bond dimension two, towards questions 4 and 5.
5. An accepted solution of the Mathlib-only statement of the two-dimensional
   area law.
6. The finite inputs of the announced gap bounds for the spin-$1$ Heisenberg
   chain: enclosures of thermal traces of small rings and variational energy
   bounds. In arXiv:2611.39275, for instance, the deduction from these
   inputs is formalized and the inputs are certified separately.
7. The dual certificate of arXiv:2611.03241 for Néel order: positive
   semidefinite blocks with rational entries.
