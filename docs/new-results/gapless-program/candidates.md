# Candidates

Two lists, made in opposite directions. **L1–L17** start from open statements in papers of Wen and
collaborators. **T1–T18** start from theorems in this repository and in `anyonx`. The
ranking is in the [research note](README.md), and the arguments are in [proofs.md](proofs.md).

*Open* means that we found no answer on 2 January 2027 in the citation lists and searches that we could reach. Recent citation lists
are incomplete. Papers marked † were read only in the abstract.

## Literature-first candidates

**L1. A gap forces a Lagrangian algebra.** Let $H$ be a finite-range Hamiltonian in the algebra $B$ of operators symmetric under a fusion category
$\mathcal C$, with a pure ground state on $B$ that has a gap. Then its condensable algebra in $Z(\mathcal C)$ is Lagrangian.
*Source:* [2212.14432](https://arxiv.org/abs/2212.14432), "a state with a non-trivial unbroken symTO must be gapless", argued physically.
*Status:* partly settled. [Levin](https://arxiv.org/abs/1903.09028) proves that a gapped $\mathbb Z_2$ chain has an order or a disorder parameter. [Kapustin–Sopenko](https://arxiv.org/abs/2401.02533)
treat anomalous groups. [Evans–Jones](https://arxiv.org/abs/2507.05185) call a state gapless by its algebra, without a Hamiltonian, and
[Jones](https://arxiv.org/abs/2612.31353) assumes splitness and duality of half-lines. The step from a gap is missing. With
[Evans](https://arxiv.org/abs/2611.27892) it would prove that all critical Temperley–Lieb–Jones chains are gapless.

**L2. A second-order transition with one relevant operator.** Is there a unitary theory with Tambara–Yamagami symmetry for $\mathbb Z_5$ whose only neutral
scalar of dimension at most two is odd under duality? *Source:* [2205.06244](https://arxiv.org/abs/2205.06244), on the structure of phase diagrams. *Status:* open.
[Lin–Zheng](https://arxiv.org/abs/2610.12079) determine which algebra can occur at such a point and assume that the point exists.

**L3. The pair of $S_3$ transitions with $c\approx1.2$.** Show that the line between the symmetric and the fully broken phase of the $S_3$ chain, and its dual
between the $\mathbb Z_3$ and $\mathbb Z_2$ phases, are of first order. *Source:* [2405.05331](https://arxiv.org/abs/2405.05331) reports $c\approx1.2$ and leaves the theory open.
*Status:* **very probably settled against criticality.** The continuum model is Ising times three-state Potts, perturbed by $\epsilon_I\epsilon_P$.
[Dorey, Provero, Tateo and Vinti](https://arxiv.org/abs/hep-th/9810202) argue from Bethe ansatz equations and Monte Carlo data that it is massive, with $1+6$ coexisting vacua on one side and
$2+3$ on the other, and [Dagnino and Szabó](https://arxiv.org/abs/2605.03001) see first-order lines in a related chain. There is no proof. The mass grows as the fifth power of the coupling, so small systems look critical.

**L4. The incommensurate region of the self-dual $S_3$ chain.** Show that it has $c=1$ and a wave number that varies continuously. *Source:* [2405.05331](https://arxiv.org/abs/2405.05331), conjectured from
chains of about 100 sites. *Status:* open.

**L5. Commensurate to incommensurate transitions have $z>1$.** *Source:* [2405.05331](https://arxiv.org/abs/2405.05331). *Status:* we prove $z\ge2$ for generic free fermions and give a fine-tuned exception
with $z=1$. Open for interacting chains, where the statement needs the word *generic*.

**L6. The smallest central charge of a symTO.** Determine the least $c$ of a unitary compact theory with unbroken $Z(\mathcal C)$. *Source:* [2212.14432](https://arxiv.org/abs/2212.14432), and
[2005.14178](https://arxiv.org/abs/2005.14178) on uniqueness. *Status:* open. Uniqueness fails for the anomalous $\mathbb Z_2$, because the compact boson realizes it at every radius. For anomalous groups
[Kobayashi–Barkeshli](https://arxiv.org/abs/2612.49180) give lower bounds for rational theories.

**L7. Does the full categorical symmetry determine the theory?** *Source:* [1912.13492](https://arxiv.org/abs/1912.13492), Section 7.3. *Status:* finite collections do not, by the
[circle examples](../what-a-symmetry-bulk-remembers.md) of this repository. Open for the category of all lines.

**L8. Is the condensable algebra the only coarse invariant of a critical state?** Are the critical and the tricritical Ising state related by a factorizable automorphism, after adding ancillas?
*Source:* [2212.14432](https://arxiv.org/abs/2212.14432), that gapless states are "largely characterized" by their maximal symTO, in the sense of [Jones](https://arxiv.org/abs/2612.31353). *Status:* open.

**L9. Stable gapless phases of a gappable symTO.** Find the least $c$ of a theory with unbroken $Z(\mathcal C)$ and no neutral relevant operator.
*Source:* [1912.01760](https://arxiv.org/abs/1912.01760), which states that gappable non-chiral edges are unstable. *Status:* that statement fails for $\mathbb Z_N$ with $N\ge5$, by the massless phase of clock
models. The general question is open.

**L10. Dualities without ancillas.** Which braided autoequivalences of $Z(\mathcal C)$ come from automorphisms of bounded spread on a given chain, without ancillas?
*Source:* [2503.21764](https://arxiv.org/abs/2503.21764), Section 4.3. *Status:* false if an automorphism means a permutation of anyons, by [Davydov](https://arxiv.org/abs/1312.7466)†. The corrected question is partly open.

**L11. Anomalies beyond the torus.** Which twisted partition functions distinguish all anomalies? *Source:* [1905.13279](https://arxiv.org/abs/1905.13279), Section 7. *Status:* the torus does not suffice
([Mignard–Schauenburg](https://arxiv.org/abs/1708.02796)†). Open for a minimal list of open tensor data.

**L12. A unitary theory for every Drinfeld centre.** *Source:* [1905.04924](https://arxiv.org/abs/1905.04924), Section 5.1. *Status:* open in general. A theory with $c=8$ for the Haagerup category was
announced in [2610.14441](https://arxiv.org/abs/2610.14441)†.

**L13. The algebra of the Heisenberg chain.** Prove the symTO that [2509.08879](https://arxiv.org/abs/2509.08879) reads from the low spectrum, with lattice translation included. *Status:* open.

**L14. An exact one-form symmetry with a gapless photon.** Construct the local unitary that dresses the Gauss law of a perturbed $U(1)$ gauge theory.
*Source:* [2301.05261](https://arxiv.org/abs/2301.05261), where its existence "is a conjecture". *Status:* open. Partial results exist for gapped discrete theories.

**L15. Order, disorder and gaplessness on the plane.** A gapped $\mathbb Z_2$ ground state has an order parameter or a disorder operator with a perimeter law.
*Source:* [2205.06244](https://arxiv.org/abs/2205.06244), Section 2.3, expected in higher dimensions. *Status:* open.

**L16. Symmetric operators on the plane determine a bulk.** *Source:* [2203.03596](https://arxiv.org/abs/2203.03596), Section 2. *Status:* open in two dimensions. On chains it is settled.

**L17. Holographic equivalence of symmetries in two dimensions.** *Source:* [2005.14178](https://arxiv.org/abs/2005.14178), Section 2.6. *Status:* settled on chains, partly settled on the plane.

### Already settled, and removed

| Claim | Outcome |
|---|---|
| Dual chains have equal spectra when all twisted sectors are included | known: [2211.03777](https://arxiv.org/abs/2211.03777), equations 40–45 |
| The same with the untwisted sector only | **false.** The dual of a gapped chain can be a frustrated ring with gap of order $1/N^2$ |
| Twisted partition functions transform under $S$ at finite size | known: [2610.08787](https://arxiv.org/abs/2610.08787), Proposition III.6 |
| Symmetric operators on a chain determine the centre $Z(\mathcal C)$ | known: [2304.00068](https://arxiv.org/abs/2304.00068) |
| A lattice realization of $a_2\leftrightarrow b$ | known: [2405.05331](https://arxiv.org/abs/2405.05331) |
| The duality exchanges the two Potts transitions of the $S_3$ chain | **false.** It fixes each of them, exchanges the two Ising transitions, and exchanges the two lines of L3 |
| No theorem forces a gapless chain when broken symmetry is allowed | **false.** See [2409.12220](https://arxiv.org/abs/2409.12220) for $N=2$, and T17 |

## Theorem-first candidates

Each entry has a statement, the result it grows from, and the outcome of the
screening. *Proved* means a paper argument in [proofs.md](proofs.md), written for
this note and unreviewed.

**T1. Exact exchange of directions, with positivity.** For an isotropic lattice model with finite
symmetry and positive transfer matrices, the trivial sector of the symTO has the largest
transfer eigenvalue at every finite size, and some other sector has an excitation below
$\frac1{L-m}\log[(\mathcal D+1)z_1(m,L)]$.
*From:* twisted sectors of MPO symmetries. *Outcome:* proved. Open: remove $z_1$.

**T2. Spin test for gaplessness.** If the weight of one sector with $\theta\neq1$ on the
$L\times L$ torus does not tend to zero, no finite band of pure phases describes the model.
*Outcome:* proved for finite groups and nonnegative weights. Open for fusion categories.

**T3. Self-dual $S_3$ models.** If $a_2\leftrightarrow b$ is exact on an isotropic lattice, then
$\frac16\le Z_{a_2}/Z_{e,e}\le\frac14$ at every size, and a finite band requires the limit $\frac14$.
*From:* the lattice duality of [2405.05331](https://arxiv.org/abs/2405.05331).
*Outcome:* proved, and tested on the Potts model. It separates $q=3$ from a first-order case.

**T4. No exact critical tensor of finite bond dimension.** *Outcome:* proved with positive
transfer matrices. Widely expected; we found no earlier proof.

**T5. Optimal approach to a critical fixed point.** With $\chi$ levels the smallest error on the
square torus is $\exp[-\frac{3}{2\pi c}\log^2\chi\thinspace(1+o(1))]$. *Outcome:* the form of the law is known
([Levin–Nave](https://arxiv.org/abs/cond-mat/0611687), [Calabrese–Lefevre](https://arxiv.org/abs/0806.3059)).
The constant is consistent with exact Ising multiplicities. Only optimality is open.

**T6. Zero-one law for MPO fusion.** An approximate fusion rule between fixed tensors, tested on
matrix product states, becomes exact exponentially in $L$ or fails by at least one in norm
along a subsequence. *Outcome:* proved. The version in operator norm is **false**.

**T7. Rigidity of unitary MPO symmetries.** Two families of unitary MPOs closer than $\sqrt3/2$ at
all large lengths are equal. *Outcome:* proved.

**T8. Commuting MPOs satisfy a Yang–Baxter equation.** *From:* the fundamental theorem for normal
tensors. *Outcome:* proved for normal stacks. The local Hamiltonian version was settled in 2025–26, so this is
a small addition.

**T9. Fusion hierarchies as length-dependent MPO fusion.** Classify families $T_a(u)$ with
$T_a(u)T_b(v)$ normal for generic $u,v$ and $T_a(u)T_b(v_0)=\sum_cs_{ab}^c(u)^L\thinspace T_c(u')$ at special points, and
show that a finite closed family has a rational central charge. *From:* length-dependent
fixed points. *Outcome:* the six-vertex case fits exactly (equation (7) of the proofs). The general
statement is open, and the last clause is only a hope.

**T10. Duality cost against correlation length.** For a duality that exchanges distinct phases, the cost per site
satisfies $\kappa\ge c/\xi$. *Outcome:* **false** with the asymptotic correlation length.
The Ising chain has $\kappa\xi\to\frac12$.

**T11. Approximate self-duality bounds the gap.** Let $\epsilon(\ell)$ be the largest change of a symmetric
observable on $\ell$ sites under $a_2\leftrightarrow b$ in the ground state of $H$, which need not be self-dual. Then
$\Delta\le C[\log(32r)/\ell+\epsilon(\ell)]$ for every $\ell$, with $r$ a Schmidt rank on $O(\ell)$ sites.
*From:* the finite-size bound recorded in [#11727](https://github.com/LionSR/TNLean/issues/11727), which is the case $\epsilon=0$.
*Outcome:* a plan, not a proof. It replaces $H$ by $H+\delta^{-1}(H)$ in that argument.

**T12. Gaplessness from a non-semisimple open algebra.** If the finite algebra of open MPOs with adjoints
has an insertion of unbounded normalized trace norm, a Hermitian symmetric chain
with $d$ ground states has gap at most $C\log(2d)/L$. *From:* the Hopf gap theorem of `anyonx` and the
open rectangle theorem. *Outcome:* two weaker hypotheses are **false**, one of them refuted by the anomalous
$\mathbb Z_2$ of the XX chain. The stated version is open beyond Hopf algebras. Within them it covers
$4^{r-1}/2$ independent interactions on $r$ sites for the Sweedler algebra.

**T13. Symmetry can forbid refinement.** A symmetric matrix product state has a symmetric refinement by an even
factor only if its channel has nonnegative determinant on every real multiplicity space. For
gapless chains the analogue is $\eta=\zeta^p$ with $\zeta\in C(G)$, where $\eta$ is the emanant symmetry.
*From:* channel roots and the fundamental theorem. *Outcome:* the first part is proved, with an example where only
the symmetry obstructs. The second part is an argument under standard assumptions on the infrared theory.

**T14. Certificate for a numerical symmetry.** Approximate open-rectangle equations imply an exact
solution nearby. *Outcome:* true by the Łojasiewicz inequality, with no effective constants.
The useful version, with explicit constants for semisimple algebras, is open.

**T15. Torus data against open data.** The torus partition functions of all symTO sectors
do not exclude the band $1+a_1+a_2+b$, which is not an algebra. Find the least open data, for example one
strip with marked ends, that excludes every such vector. *Outcome:* the negative part is a finite computation.
The positive part is open.

**T16. Dualities of open systems.** A duality preserves the relaxation rate of symmetric operators,
and does not preserve that of charged ones. *Outcome:* a two-line counterexample shows
the failure. The corrected statement, with strings included, adds little to the unitary case.

**T17. Two dual charges leave no gapped ground state.** On a clock chain of any order $N$, no finite-range Hamiltonian that commutes
with $Q=\sum q(X_j)$ and with its dual $\sum q(Z_j^\ast Z_{j+1})$ has a gapped ground state, symmetric or not. The same holds for the symmetry span of
[2611.03164](https://arxiv.org/abs/2611.03164). *From:* open MPO duality and the question of direction 3. *Outcome:* proved, without matrix product states or field theory. The case $N=2$ was known ([2412.18606](https://arxiv.org/abs/2412.18606)).
The same analysis shows the limits of the example: its chain always splits into two decoupled copies, and we find only the integrable charges as Hamiltonians.

**T18. Self-duality with an anomalous dihedral group.** A chain that is self-dual under gauging $s$ and has an anomalous dihedral symmetry of order $2n$ with $n\ge5$ odd
has no finite band of pure split states. *From:* duality orbit counts. *Outcome:* proved, and broken symmetry is included. We do not know a Hamiltonian that satisfies the hypotheses.
