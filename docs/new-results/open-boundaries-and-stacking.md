# What a periodic trace forgets about stacking

A matrix product operator (MPO) has two directions of composition.
Concatenating sites multiplies bond matrices. Stacking operators
contracts physical indices. An open boundary can see a degree of freedom
that survives the first operation and disappears under a periodic trace.
How much memory must a description compatible with both operations retain?

* A two-dimensional Jordan bond has trivial periodic fusion data, yet
  one fixed boundary rules out **every finite stacking quotient**.
* For the Fibonacci $\tau$ tensor on plaquette and edge pairs, a stack of
  $n$ layers has $3^n$ bond coordinates. The following are the least fixed
  linear boundary dimensions for **all nonempty words and all open entries**.

| Layers $n$ | Original | Right input | Left output and interior |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 3 | 3 |
| 2 | 9 | 8 | 5 |
| 3 | 27 | 16 | 8 |
| 4 | 81 | 26 | 13 |
| $n\ge3$ | $3^n$ | $2F_{n+3}$ | $F_{n+3}$ |

Here $F_0=0,F_1=1$. The two results concern different requirements.
The first concerns one common finite space for stacking. The second
optimizes boundaries separately at each depth.

## 1. A length counter cannot pass through a finite stacking quotient

Let $X_{uv}=\prod_i x_{u_i v_i}$ in site order in the complex free
algebra on the physical pairs of a finite nonempty alphabet. Stacking uses
$\Delta x_{ij}=\sum_m x_{im}\otimes x_{mj}$. Let $q$ be any linear map
to a finite-dimensional space $V$. Require a linear
$\delta:V\to V\otimes V$ such that for all positive lengths $L$,

$$
\delta q(X_{uv})=\sum_{|z|=L}q(X_{uz})\otimes q(X_{zv}).
$$

**Scalar test.** If a fixed functional $f$ on $V$ gives
$fq(X_{uv})=c_L\delta_{uv}$ for every $u,v$ of length $L$, only
finitely many $c_L$ can occur. Indeed, the single endomorphism
$(f\otimes\mathrm{id})\delta$ sends $q(X_{uu})$ to $c_Lq(X_{uu})$.
Whenever $c_L\ne0$, applying $f$ shows this vector is nonzero.
This uses neither a product on $V$ nor a counit or empty word.

Take $A^{ij}=\delta_{ij}U$ where $U=I+E_{12}$ on $\mathbb C^2$.
Since $U^L=I+LE_{12}$, the periodic operator is $2I$ while
$e_1^*A_{uv}e_2=L\delta_{uv}$. The scalar test rules out even this
single coefficient. In particular no morphism to a finite-dimensional
bialgebra can carry the full bond representation. Surjectivity is
unnecessary. A split pair of identity copies has the same periodic
operators. The Jordan tensor is reducible, and $2I$ is not unitary.
There is no obstruction here to realizing the periodic data alone.

## 2. Five outputs and eight inputs from nine coordinates

Work in the F-symbol gauge. Write $s=\varphi^{-1/2}$, so $s^4+s^2=1$.
Index a bond by $0=(1,\tau),1=(\tau,1),2=(\tau,\tau)$.
A physical site has a plaquette and an edge. For a fixed edge, the
output and input plaquettes select a row by its two endpoints. Edges
must agree on the physical output and input. The unit edge uses the
identity matrix, and the $\tau$ edge uses

$$
T=\begin{pmatrix}0&s^2&s\\1&0&1\\1&s&-s^2\end{pmatrix}.
$$

Stack $n$ copies. Shared plaquettes must agree, so the nonzero rows
are paths $C$ of $n$ directed bonds. Their counts by terminal vertex
start at $(1,2)$ and change by $(a,b)\mapsto(b,a+b)$.
Thus $c=|C|=F_{n+3}$. Summing letters over both plaquettes gives
$P$ for the unit edge and $PW$ for $\tau$, where $P$ projects onto
paths and $W=T^{\otimes n}$. Each row occurs once in each sum.

For letters $M_h$, retaining all pairings $\alpha M_w\beta$ means
retaining $M_w\beta$ for each input $\beta$. A fixed linear encoding
$J$ of $\beta$ works exactly when
$\ker J\subseteq K=\bigcap_h\ker M_h$. Single letters force the
inclusion, and the last letter kills $K$. The quotient by $K$ attains
the minimum. Likewise the least fixed output space is the sum of
letter images, here precisely the paths because $P$ is a sum of letters.
Since $K=\ker P\cap\ker(PW)$, the minimum input dimension is

$$
c+\operatorname{rank}B_n,\qquad B_n=W_{C,C^c}.
$$

**Hand check.** With two layers take rows $01,02,10,21,22$ and
columns $00,11,12,20$. Then

$$
B_2=\begin{pmatrix}
0&0&s^2&s\\
0&s^3&-s^4&s\\
0&0&0&0\\
1&0&s&-s^2\\
1&s^2&-s^3&-s^2
\end{pmatrix}.
$$

The first, second and fourth rows on columns $00,12,20$ have
determinant $s$. The vector $(-s^2,1,s^3,-s^4)^t$ is killed. Thus
$5+3=8$ inputs are necessary and sufficient.

**Why fixing the edge changes the answer.** With only the $\tau$ edge,
the only test is $PW$. Its rank is $c$ because $T$ is invertible.
With both edges, one must retain $P$ as well. At two layers this
changes the input minimum from five to eight. The single-register
comparison is an immediate calculation here.

A tempting shortcut fails. Keep only path inputs, extending the
compressed matrices by zeros. For both physical pairs $(1,\tau)$,
take the left row $01$ and the right input $12$. The true entry
$T_{01}T_{12}=s^2=1/\varphi$ becomes zero. This is a virtual
boundary test. No physical control of the virtual bond is assumed.

## 3. Why the doubling persists

Suppose a combination of path rows at depth three vanishes on all
non-path columns. Test columns with a non-path first pair and any
last digit. Since $\det T=1+s^2$, one can separate the last row digits.
For last digit $0$ the possible prefixes are $01,21$, independent in
$B_2$. For last digit $1$ or $2$ they are $02,10,22$, with $02,22$
independent and $10$ zero. Only rows $101,102$ can remain.
Now test non-path last pairs. Their suffixes $01,02$ are independent
in $B_2$, so both coefficients vanish. Thus $B_3$ has full row rank.

At greater depth use non-path first triples and arbitrary remaining
columns. The restricted path rows are a subset of the independent rows
of $B_3\otimes T^{\otimes(n-3)}$. Lean uses an explicit inverse on
columns $0,1,2,4,5,9,13,16$ of $T^{\otimes3}$ in zero-based
lexicographic order, with arithmetic in $\mathbb Z[s]$.

**What to keep at the cut.** Let $R$ restrict to paths and $E$ extend
by zero, with $ER=P$. Set $A_h=RM_hE$. For any prefix $w$ and last
letter $h$,

$$
M_{wh}=E A_w (RM_h),\qquad \operatorname{tr}M_{wh}
=\operatorname{tr}A_{wh}.
$$

The last site reads the right boundary through a letter-dependent map
$RM_h$. Only $c$ coordinates travel through the interior. Including
the empty word forces $3^n$ input coordinates. Blocking $b>0$ sites
preserves both minima because $M_h=P^{b-1}M_h$ is a linear combination
of length-$b$ products. For $n\ge2$ their common input dimension exceeds
$c$, ruling out even a factorization $L D_w J$ through $c$ fixed
coordinates. A simultaneous similarity to a path block plus zeros
would give such a factorization.

## Scope and sources

* [Bultinck et al., §3.2, (19)–(21), Appendix D.1.1, (149)–(151)](https://arxiv.org/abs/1511.08090)
  already distinguish periodic fusion from a local decomposition and
  give the Fibonacci string-net data. The exact ranks above use TNLean's
  full **pair** tensor. The old split square in
  the blueprint's *Asymmetric compression of the stacked square* fixes the edge to $\tau$.
  The exact F-symbol isometries in [#11449](https://github.com/LionSR/TNLean/pull/11449)
  use **triples**. Changing the physical alphabet changes the test.
* [Molnár et al., Theorem 3.1 and Definition 4.1](https://arxiv.org/abs/2204.05940)
  start with a finite coalgebra and an injective representation of its
  dual for the MPS construction, and assume a multiplicative coproduct
  for a pre-bialgebra. The Jordan test asks whether suitable finite
  data can exist for the given open tensor. The Jordan argument uses
  the free letter coproduct of [#11419](https://github.com/LionSR/TNLean/pull/11419).
  The separate periodic integrality result in that PR assumes
  admissible, pairwise gauge inequivalent labels.
* For a one-letter alphabet, the classical independence of distinct
  grouplikes already gives the bialgebra obstruction
  ([Duchamp, Grinberg and Minh, Corollary 3.4](https://arxiv.org/abs/2009.10970)).
  Compare [Banica and Bichon, Proposition 3.1](https://arxiv.org/abs/0807.3827)
  for group-algebra Hopf images. With several letters, $x_{00}$ itself
  need not be grouplike. The scalar test treats the entire physical matrix.

The fixed-boundary lemma is elementary linear algebra. The contributions
here are its exact evaluation at every depth for these pair tensors and
the finite-quotient obstruction with only positive-word compatibility.
No priority or general classification claim is intended.

## Reproduction

From the TNLean root with the prebuilt Mathlib cache, run

```bash
scripts/lake_build_locked.sh -- lake build TNLean.MPS.Examples.MultiBlock.JordanStack \
  TNLean.MPS.Examples.Fibonacci.PairStackBlocking
scripts/check_policies.sh
python3 scripts/blueprint_decls.py
```

* [Scalar test](../../TNLean/MPS/FundamentalTheorem/OperatorProduct/LetterSpectrum.lean)
  and [Jordan application](../../TNLean/MPS/Examples/MultiBlock/JordanStack.lean)
  end at `MPSTensor.JordanBoundary.not_exists_bialgebra_factor`.
* [Fixed boundary dimensions](../../TNLean/MPS/Operator/Boundary/BoundaryDimensions.lean)
  apply to arbitrary complex tensor letters.
* In `FibonacciCompression.PairStack`, the index counts extra layers
  after the first. [Cap and witness](../../TNLean/MPS/Examples/Fibonacci/PairStackCap.lean)
  are `evalWord_cap` and `two_copy_entry`. The [input theorems](../../TNLean/MPS/Examples/Fibonacci/PairStackRanks.lean)
  are `inputDim_one`, `inputDim_two`, `inputDim_three_add`. The
  [blocking obstruction](../../TNLean/MPS/Examples/Fibonacci/PairStackBlocking.lean)
  is `no_blocked_factor`.
