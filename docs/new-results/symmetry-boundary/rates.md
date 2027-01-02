# Endpoint gaps as probabilities of propagation

These identities explain which finite excitation is measured by the
[strip estimate](strip.md). Keep the notation there, with
$N\ge2$. In the free strip let $R$ be the number of distinct primal
clusters touching both ends in time. Write
$\Delta_a=E_1(H_a)-E_0$ for $a>0$, and
$\gamma=E_2(H_0)-E_0$ for the first excitation in the vacuum block.

## The open charge

For each $r\ge1$ with $2r\le k$ and $r\le N$,

$$
    \Delta_{2r}=
       -\lim_{T\to\infty}\frac1T\log\mathbb P_{FF,T}(R\ge r).  \tag{1}
$$

Indeed a diagram before closing the two ends has $2R$ through
strands. Around each boundary-touching component its thin outer
boundary pairs consecutive contacts in circular order. There are
two changes of end if and only if both ends occur. Holes give
closed circles and do not affect this count.

Use all plain link patterns with $a=2r$ ordered defects and project
the defects onto $a$. They span $V_a$ because all other diagrams
have a turnback there. For every plain transfer diagram $D$ its
entries between these patterns are nonnegative. They vanish unless
all defects reach the opposite end. The surviving entries are
powers of $\delta$ since straight propagation gives the identity
on $a$. There is such an entry precisely when $D$ has at least
$a$ through strands. Match its same-end arcs and keep the first
$a$ through strands at each end, capping the remaining ones in
consecutive pairs. The same construction works for $a=0$.

Consequently the sum of the entries for a given $D$ is bounded
above and below by positive multiples of
$\langle F|D|F\rangle\,1_{\{R\ge r\}}$. The constants may depend
on $N$. Closed loops cancel from the ratio and there are only
finitely many remaining diagrams. After summing the positive
expansion, the sum of entries is comparable with
$\|\exp(TS_a)\|$. Indeed the synthesis map from the spanning
patterns has a bounded right inverse in each fixed volume, and
the compressed matrix has nonnegative entries. The $a=0$ comparison
also proves $\langle F|\exp(TS_0)|F\rangle\asymp_N e^{-T E_0}$.
Taking logarithms proves (1). This argument does not require that
the spanning diagrams remain independent at a root of unity.

## The first neutral excitation

The full gap is $\Delta_2$. More precisely,

$$
       \Delta_2\le\gamma,\qquad
       \gamma\le\Delta_4\quad\text{when }k\ge4 .                 \tag{2}
$$

The charged thresholds are ordered by (1). For the first inequality,
changing the end wiring in a fixed width strip costs a factor bounded
in terms of $N$ by (2) of [the strip proof](strip.md). Thus the
error $1-\rho(T)$ there is at most
$C_N\mathbb P_{FF,T}(R\ge1)$. For large $T$ its comparison (3)
bounds every link-pattern matrix element of

$$
       e^{-T(H_0-E_0)}-|\Omega\rangle\langle\Omega|
$$

by a constant times this probability. The same holds in operator
norm by the spanning property. Its norm is $e^{-T\gamma}$.

For the other inequality consider just $F$ and the fully wired cap
$W$. Let $m_t,m_b$ count the clusters touching the top and bottom
in the original free sample. Wiring one end multiplies the random
weight by $u_i=q^{1-m_i}$, in addition to the deterministic factor
$\delta^{N-1}$. Wiring both multiplies it by
$u_tu_b q^{(R-1)_+}$ with the two deterministic factors. Indeed
the second merge saves $R-1$ identifications if $R>0$.
Positive association of $u_t,u_b$ gives

$$
 \frac{Z_{WW}Z_{FF}-Z_{WF}^2}{Z_{FF}^2}
 \ \ge\ \delta^{2(N-1)}(q-1)q^{2(1-N)}
                \mathbb P_{FF,T}(R\ge2).
$$

The determinant on the left before division by $Z_{FF}^2$ is an
entry of the exterior square of the transfer operator. Its norm
bound uses the product of the two largest eigenvalues. Hence the
left side is at most $C_N e^{-T\gamma}$. Apply (1) with $r=2$.
For $k=2,3$ the same probability bound holds but the endpoint
$4$ is unavailable. The all-level count already gives the
order of $\gamma$ in those cases.
