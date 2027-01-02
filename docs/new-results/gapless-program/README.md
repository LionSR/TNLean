# From tensor theorems to gapless physics: a research programme for review

**Status: a proposal, 2 January 2027.** Nothing here is checked in Lean. Arguments marked *proved* are paper
arguments written for this note and read by nobody else. No issues were opened.

We searched in two directions. One started from open statements in papers of Wen and
collaborators, and checked what has been settled since. The other started from
our own theorems on matrix product operators, fixed points, open rectangles and refinement. The result is a list of
[35 candidates](candidates.md), 17 and 18 of them, with precise statements. We tried to prove or refute each theorem-first candidate. The
[arguments and counterexamples](proofs.md) and the [finite checks](checks.py) are in this directory. Five directions remain.

## Three results that change the plan

1. **The $S_3$ pair with $c\approx1.2$ is the wrong first test.** The transition from the symmetric to the fully broken phase, and its dual between the $\mathbb Z_3$ and $\mathbb Z_2$
   phases, are very probably of first order, with 7 and 5 coexisting vacua
   ([Dorey et al.](https://arxiv.org/abs/hep-th/9810202), [Dagnino–Szabó](https://arxiv.org/abs/2605.03001)). This rests on Bethe ansatz and numerics, not on a theorem. The mass grows as the fifth power of the coupling, so
   short chains look critical. The duality exchanges the two *Ising* transitions, and maps each Potts transition to itself. These are the clean tests.
2. **Equality of spectra under $VH=H'V$ is known, sector by sector** ([Lootens, Delcamp and Verstraete](https://arxiv.org/abs/2211.03777)). With the untwisted sector alone it is
   false: the dual of a gapped chain can be a frustrated ring with gap of order $1/N^2$. The open questions concern charged sectors, finite-size rates and local observables.
3. **Enforced gaplessness can be proved on the lattice, with broken symmetry excluded** (T17). The proof covers the recent example of
   [Ando and Ohmori](https://arxiv.org/abs/2611.03164), which was argued with field theory. It also shows a limit of that example: the chain splits into two decoupled copies, and we find only integrable Hamiltonians. Symmetries that are not semisimple
   leave many interacting Hamiltonians.

## Ranking

Scores from 1 to 5, our judgement. The order weighs the scores together with how soon a first theorem is in reach.

| | Direction | Physics | Novelty | Tensor networks | Main risk |
|---|---|---|---|---|---|
| **F1** | Duality and finite-size gaps | 4 | 3 | 5 | rates may need more than $1/L$ arguments |
| **F2** | Enforced gaplessness for all gapped ground states | 5 | 4 | 4 | strong competition on the general theorem |
| **F3** | Gap cost of non-semisimple operator symmetries | 3 | 5 | 5 | examples may all be shifted fermions |
| **F4** | Symmetric refinement and continuum limits | 3 | 4 | 4 | the gapless part needs assumptions |
| **F5** | Transitions with one relevant operator | 4 | 3 | 3 | mostly numerical at first |

We recommend to start with F1, as you suggested, and to run F2 next to it, because both use the same statement about order and disorder operators.

### F1. Duality and finite-size gaps

**Question.** What does an exact MPO duality force on the low levels of a finite chain?

**Target theorem.** Let $H$ be a translation-invariant chain of finite range with $S_3$ symmetry, self-dual under $a_2\leftrightarrow b$. Then its gap in the
neutral sector is at most $CL^{-1+o(1)}$.

*Known.* [Levin](https://arxiv.org/abs/1903.09028) proves $L^{-1/2+o(1)}$ for self-dual Ising chains. The bound recorded in [#11727](https://github.com/LionSR/TNLean/issues/11727) gives $\log(32r)/L$ for $S_3$, in terms of a Schmidt rank $r$.

*Done here.* On isotropic lattices, exchange of the two directions and positivity give inequalities at every size (T1). For self-dual $S_3$ models
$\frac16\le Z_{a_2}/Z_{e,e}\le\frac14$, and a finite band of phases forces the limit $\frac14$ (T3). Twisted partition functions on a long torus exclude a finite band, and for critical Potts
models this is rigorous (T2).

*Next.* (a) Replace the Schmidt rank by an area-law argument. (b) Prove the version for approximate self-duality (T11), which can be applied to numerical ground states. (c) Find the least open data that exclude
$1+a_1+a_2+b$, which every torus test accepts (T15). This is where your fourth direction enters: torus data and modular
transformations alone are not complete.

*What would refute it.* A self-dual $S_3$ chain with a unique neutral ground state and a neutral gap that decays more slowly than $1/L$.

### F2. Enforced gaplessness for all gapped ground states

**Question.** Which symmetries forbid a gap for every local Hamiltonian, when broken symmetry is allowed?

**Target theorem.** A gapped ground state of a finite-range Hamiltonian with MPO symmetry $\mathcal C$ has a Lagrangian condensable algebra (L1). No finite bond
dimension is assumed.

*Done here.* T17 for two dual charges on clock chains of every order $N$. The case $N=2$ [was known](https://arxiv.org/abs/2412.18606). T18 for a self-dual chain with an anomalous dihedral group of order at least ten, where only finite symmetries occur and the proof counts vacua.

*Next.* (a) **Before anything else**, count the Hamiltonians for T18. This is linear algebra at each range. If only constants survive for all realizations, the finite case is empty and should be dropped. (b) Prove L1 for group symmetries with MPO
representatives, where the splitting of a gapped state is available, and then for fusion categories. (c) Combine with [Evans](https://arxiv.org/abs/2611.27892) to obtain that critical Temperley–Lieb–Jones chains are gapless.

*What would refute it.* For L1, a gapped state on a symmetric algebra without the split property.

*Role of our theorems.* The open-rectangle theorem should supply the operators that move charges, with explicit tensors. General MPS classification is only the special case of exact finite bond dimension.

### F3. Gap cost of non-semisimple operator symmetries

**Question.** Is there a Goldstone theorem for MPO algebras that are not semisimple?

**Target theorem.** Let the open MPOs of a symmetry and their adjoints span algebras of bounded dimension, with an element whose normalized trace norm is unbounded. Then a Hermitian symmetric
chain with $d$ ground states has gap at most $C\log(2d)/L$.

*Known.* The theorem in `anyonx` for finite-dimensional Hopf algebras. We found no other theorem of this kind. [Delcamp, Heng and Yu](https://arxiv.org/abs/2412.19635) study non-Hermitian chains with such symmetry. Bounds for
Goldstone fermions must still be compared.

*Done here.* Two weaker hypotheses are refuted (T12). The first counterexample is the anomalous $\mathbb Z_2$ of the XX chain, whose open algebra is not semisimple and yet allows a gap. The Sweedler algebra leaves $4^{r-1}/2$ symmetric operators on $r$ sites, so this class is truly interacting.

*Next.* (a) Replace the antipode in the Hopf proof by the coefficient tensors of the open-rectangle theorem. (b) Find an example that is not a fermion shift in disguise. Without one the physical interest stays limited.

### F4. Symmetric refinement and continuum limits

**Question.** When does a symmetric chain have a symmetric refinement, and which symmetries forbid it?

**Target theorem.** A covariant version of the theorem on [continuum limits of matrix product states](https://arxiv.org/abs/1708.00880), first for finite groups and then for module categories.

*Done here.* An example where a refinement exists, a symmetric one by an odd factor exists, and a symmetric one by an even factor does not (T13). A proof that an exactly scale-invariant tensor of finite bond dimension is
topological, under a positivity assumption (T4).

*Next.* The condition $\eta=\zeta^p$ for gapless chains, where $\eta$ is the internal symmetry that translation becomes at low energy. First prove it for free fermions, where the continuum limit is controlled.

### F5. Transitions with one relevant operator

**Question.** Does the symTO predict where a second-order transition exists, or only which ones are allowed (L2)?

**First case.** $\mathbb Z_5$ with Kramers–Wannier duality. Scan self-dual MPO-symmetric chains, and use the tests of T2 and T3 to separate continuous from first-order lines. This is numerical work, and a negative scan
proves nothing. It should wait until the tests of F1 exist.

## Your four directions

| Proposal | Outcome |
|---|---|
| 1. MPO fundamental theorem to microscopic symTO | On infinite chains the reconstruction is known ([Jones](https://arxiv.org/abs/2304.00068)). It remains as the tool inside F2 and F3, and as the question which dualities need no ancillas (L10) |
| 2. MPO duality to gapless transitions | F1, with the corrected $S_3$ tests |
| 3. Fundamental theorem and enforced gaplessness | F2, where broken symmetry is excluded separately |
| 4. Transfer matrices and maximal symTO | Joined to F1. Exact modular covariance is known, and torus data are incomplete |

## Refuted on the way

* An approximate fusion rule between fixed MPO tensors becomes exact exponentially fast, or fails by at least one. True on matrix product states, false in operator norm (T6).
* The cost of a duality per site is at least $c/\xi$. False (T10).
* Any radical of the open symmetry algebra costs energy. False (T12).
* Commensurate to incommensurate transitions have $z>1$. True for generic free fermions, with a fine-tuned exception (L5).
* Enforced gaplessness leaves only integrable Hamiltonians. Suggested by T17, and false for the Sweedler algebra.

## Decisions for you

1. Is F1 with F2 the right pair to start with, or do you prefer F3, which is more original and closer to our own theorems?
2. Should T17 be written up now as a short separate note? It is complete as an argument, but needs a careful second reading and a comparison with the literature on Onsager charges.

## Files

* [candidates.md](candidates.md): all candidates with sources and status, and claims that were already settled.
* [proofs.md](proofs.md): arguments and counterexamples.
* [checks.py](checks.py): finite checks, about four seconds with NumPy.
* [winding.c](winding.c): cluster simulation for the table in T3.
