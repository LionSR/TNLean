# Reflection-based and block-switched preparation of injective PEPS and Gibbs states

## 1. Statement and scope

Let $G=(V,E_G)$ be a finite graph of bounded local interaction geometry ($\kappa$)
and polynomial ball growth of dimension $D$, with local Hilbert-space dimensions
at most $d$. Consider a normalized vector $\Omega$ that spans the unique common
kernel of bounded positive semidefinite local constraints $P_e$ ($\|P_e\|\le 1$),
and mutually commuting positive local filters $Q_1,\dots,Q_N$ satisfying
$q_0\le Q_i\le 1$ for $0<q_0\le 1$. The target state is the normalized filtered
vector
$$
  |\varphi\rangle = \frac{Q_1\cdots Q_N |\Omega\rangle}{\|Q_1\cdots Q_N |\Omega\rangle\|}.
$$
This covers vertex-injective PEPS (via right polar decomposition of site tensors
into local isometries and positive virtual filters on Bell pairs) and
purifications of commuting Gibbs states $\rho_\beta = e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$
after shifting each local term by its norm.

Replacing the staged adiabatic evolution of Ge, Molnár and Cirac [1] by
localized phase reflections about instantaneous ground states yields explicit
exponents in both the logarithm and the spectral gap $0<\delta\le 1$, improves
the depth further when whole blocks of filters are switched together, and gives
$N$-independent depth and locality bounds for local observables.

Put
$$
  r(\delta) = \delta,\quad \ell(x) = 1,\quad p = D + 1 \qquad (\text{sweeps}),
$$
$$
  r(\delta) = \sqrt{\delta},\quad \ell(x) = 1 + \log x,\quad p = \max(D, 1) \qquad (\text{quantum walk}),
$$
and write
$$
  \Lambda(x) = \frac{1 + \log x}{r(\delta)}.
$$
Every constant below depends only on $q_0$, $\kappa$, $D$, and $d$, and is
independent of $N$, $\varepsilon\in(0,1]$, and $\delta\in(0,1]$. Gates are
arbitrary two-site unitaries (one-site unitaries are free). In the full-state
preparation theorems all ancilla qubits start and end in $|0\cdots 0\rangle$ up
to the stated error $\varepsilon$; the local-observable rows certify
`IsLocallyPreparedWithin` on system observables (tensored with the identity on
the ancillas) without a separate global ancilla-cleanup bound.

| Target within $\varepsilon$ | Gap $\delta$ assumed for | Ancilla qubits | Depth | Two-site gates |
| --- | --- | --- | --- | --- |
| Full state (norm up to phase) | First $n<N$ filters | $O(N\Lambda^{p})$ | $O(N\Lambda\,\ell(\Lambda))$ | $O(N\Lambda^{D+1})$, $\Lambda=\Lambda(N/\varepsilon)$ |
| Full state (norm up to phase) | All subsets of filters | $O(N\Lambda^{p})$ | $O(\Lambda^{D+1}\ell(\Lambda))$ | $O(N\Lambda^{D+1})$, $\Lambda=\Lambda(N/\varepsilon)$ |
| All observables on $\le m$ sites | All subsets of filters | $O(N\Lambda_m^{p})$ | $O(\Lambda_m^{D+1}\ell(\Lambda_m))$ | $O(N\Lambda_m^{D+1})$, $\Lambda_m=\Lambda(m/(\delta\varepsilon))$ |
| Full state (doubling lattice) | All values $u\in[0,1]^N$ | $O(N\Lambda_N)$ | $O(\sqrt{\Lambda_N^{D}/\delta}\,\Lambda_N\,\ell(\Lambda_N))$ | $O(N\sqrt{\Lambda_N^{D}/\delta}\,\Lambda_N)$, $\Lambda_N=\Lambda(N/(\delta\varepsilon))$ |
| All observables on $\le m$ sites (doubling lattice) | All values $u\in[0,1]^N$ | $O(N\Lambda_m)$ | $O(\sqrt{\Lambda_m^{D}/\delta}\,\Lambda_m\,\ell(\Lambda_m))$ | $O(N\sqrt{\Lambda_m^{D}/\delta}\,\Lambda_m)$, $\Lambda_m=\Lambda(m/(\delta\varepsilon))$ |

**Local dependence of expectation values.** Under the uniform gap $\delta\in(0,1]$
over all subsets of filters, any observable $O$ supported on at most $m\ge 1$
sites has expectation value within $\varepsilon\|O\|$ of its expectation value in
the state keeping only the filters at graph distance at most
$C(1+\log(m/(\delta\varepsilon)))/\sqrt{\delta}$ from $\operatorname{supp}(O)$,
with $C$ independent of $N$.

**High-temperature commuting Gibbs states without a gap assumption.** For
Bell-pair constraints with filters sufficiently close to the identity—and in
particular for commuting interactions with $\|h_i\|\le 1$ at
$0\le\beta\le\beta_0(\kappa,D,d)$—the parent Hamiltonian
has spectral gap at least $1/2$ for *all* interpolated filter values
$u\in[0,1]^N$ (`Filtered/HighTemperature.lean`, `exists_isGapped_of_isBounded`;
the Bell-constraint hypothesis is essential, since arbitrary PSD constraints
need not have gap $\ge 1/2$ even at $Q_i = I$). On a doubling lattice, block
switching then prepares a
purification of $\rho_\beta$ unconditionally (no gap hypothesis) in depth
$O(L^{D/2+1})$ (up to $1+\log L$ for the quantum walk) with $O(N L^{D/2+1})$
two-site gates and $O(N L)$ ancillas, where $L = 1 + \log(N/\varepsilon)$, and
reproduces all $m$-site expectation values with $L = 1 + \log(m/\varepsilon)$,
independent of $N$.

**Relation to earlier work.** Ge, Molnár and Cirac [1, Eqs. (1) and (2)] prove
$O(N\operatorname{polylog}(N/\varepsilon))$ gates and
$O(\operatorname{polylog}(N/\varepsilon))$ depth by staged Gevrey adiabatic
evolution, without specifying the polylogarithmic exponents or the gap
dependence, and note in a footnote that the uniform gap holds below a critical
inverse temperature $\beta_c$. The reflection and block-switching results above
strengthen those bounds by giving explicit exponents in $\log(N/\varepsilon)$
and $1/\delta$ (including the quadratic improvement $1/\delta\to 1/\sqrt{\delta}$
via Szegedy-type walk reflections [2] and the detectability lemma [3]), cutting
the depth exponent from $D+1$ to $D/2+1$ under the stronger all-values gap on
doubling lattices (which holds automatically at high temperature), and removing
the $N$-dependence from both the circuit depth and the filter influence radius
for local observables. No claim of optimality of the exponents is made. See also
[`docs/paper-gaps/gmc15_preparation_resources.tex`](../paper-gaps/gmc15_preparation_resources.tex)
for the exact readings of [1] and the additional hypotheses of the block
theorems.

## 2. Proof outline

1. **Two-reflection state transfer.** Given unit vectors $u,v$ with
   $|\langle v,u\rangle|\ge 1/2$, two phase reflections
   $(1-a|u\rangle\langle u|)(1-b|v\rangle\langle v|)$ with $|1-a|=|1-b|=1$ map
   $u$ to $v$ up to a global phase (`phaseReflection`, QICLean).
2. **Localized ground-state reflection circuits.** For a frustration-free parent
   Hamiltonian with gap $\gamma$ and local terms coloured by disjoint supports,
   a word of sweeps of local kernel projections contracts the orthogonal
   complement of the ground state by $(1+\gamma/(g+1)^2)^{-t/2}$ (detectability
   lemma). Coherent flag measurements and a binary zero-test tree implement a
   reflection directly by sweeps ($t=O(\log(1/\eta)/\gamma)$) or quadratically
   faster via Chebyshev walk polynomials ($s=O(\log(1/\eta)/\sqrt{\gamma})$).
   When the input violates only constraints in a region $K_0$, the light cone of
   the layered word restricts the circuit to a neighbourhood of radius
   $O(s)$ around $K_0$ without extra error.
3. **Single-filter and block schedules.** Switching one filter $Q_n$ in
   $\lceil 3/q_0\rceil$ increments keeps consecutive overlaps at least $1/2$.
   Ordering filters by a colouring of overlapping light cones gives depth
   $O(\Lambda^{D+1}\ell(\Lambda))$. On a doubling lattice, grouping filters into
   blocks of radius comparable to the light cone yields a constant number of
   block colours; changing all $M$ filters in a block simultaneously by step
   $h=O(\sqrt{\delta/M})$ keeps consecutive overlaps at least $1/2$, reducing
   the number of steps per block from $O(M)$ to $O(\sqrt{M/\delta})$ and the
   overall depth to $O(\sqrt{\Lambda^D/\delta}\,\Lambda\,\ell(\Lambda))$.
4. **Local observables and high-temperature gap.** Conjugating an observable
   $O$ on $m$ sites backward through a coloured schedule leaves it unchanged by
   every step outside its backward light cone, yielding both the local
   dependence bound and $N$-independent local preparation circuits. For filters
   near the identity, writing $Q_i = e^{-t(h_i+1)}$ embeds the commuting parent
   Hamiltonian above the high-temperature non-commuting parent Hamiltonian of
   [1, Supplemental Material, Theorem 14], proving gap $\ge 1/2$ for all
   interpolated filter values $u\in[0,1]^N$.

## 3. Formal results

All statements are formalized without `sorry` or extra axioms (depending only on
`propext`, `Classical.choice`, `Quot.sound`) across PR
[#11420](https://github.com/LionSR/TNLean/pull/11420) and its QICLean foundation
[QICLean#1725](https://github.com/LionSR/QICLean/pull/1725):

- **Single-filter reflection bounds**:
  [`CommutingFilters.exists_reflection_preparation_gateCount`](../../TNLean/PEPS/ParentHamiltonian/Filtered/ReflectionPreparation.lean)
  and [`CommutingFilters.exists_reflection_preparation_depth`](../../TNLean/PEPS/ParentHamiltonian/Filtered/ReflectionPreparation.lean).
- **Local dependence and $N$-independent local observable preparation**:
  [`CommutingFilters.exists_local_dependence`](../../TNLean/PEPS/ParentHamiltonian/Filtered/LocalPreparation.lean),
  [`CommutingFilters.exists_local_preparation`](../../TNLean/PEPS/ParentHamiltonian/Filtered/LocalPreparation.lean),
  and [`Gibbs.exists_local_preparation_highTemperature`](../../TNLean/PEPS/ParentHamiltonian/Filtered/LocalPreparation.lean).
- **Block-switched preparation and unconditional high-temperature bounds**:
  [`CommutingFilters.exists_block_preparation`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockPreparation.lean),
  [`CommutingFilters.exists_local_block_preparation`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockPreparation.lean),
  [`Gibbs.exists_block_preparation_highTemperature`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockStates.lean),
  and [`Gibbs.exists_local_block_preparation_highTemperature`](../../TNLean/PEPS/ParentHamiltonian/Filtered/BlockStates.lean).
- **Unconditional high-temperature all-values gap**:
  [`CommutingFilters.exists_isGapped_of_isBounded`](../../TNLean/PEPS/ParentHamiltonian/Filtered/HighTemperature.lean)
  and [`Gibbs.exists_isGapped`](../../TNLean/PEPS/ParentHamiltonian/Filtered/HighTemperature.lean).
- **QICLean reflection & walk circuit core**:
  `QuantumCircuit.exists_groundStateReflection_circuit`,
  `QuantumCircuit.exists_walkReflection_circuit`, and
  `ManyBody.HighTemperature.exists_isGapped_parentHamiltonian` in
  [QICLean#1725](https://github.com/LionSR/QICLean/pull/1725).

## References

1. Y. Ge, A. Molnár, and J. I. Cirac, *Rapid adiabatic preparation of injective
   PEPS and Gibbs states*, Phys. Rev. Lett. **116**, 080503 (2016),
   [arXiv:1508.00570v2](https://arxiv.org/abs/1508.00570v2).
2. M. Szegedy, *Quantum speed-up of Markov chain based algorithms*, FOCS 2004.
3. A. Anshu, I. Arad, and T. Vidick, *Simple proof of the detectability lemma
   and spectral gap amplification*, Phys. Rev. B **93**, 205142 (2016).
