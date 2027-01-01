# Counting the missing bits on an open cut

The [circle theorem](circle-defect-classification.md) says that the
set of unmarked finite symmetry bulks of a rational circle determines
$N=ab$, where $R^2=a/b$ in lowest terms. How much more must we
measure to recover $a/b$ up to inversion?

**Answer.** Let $N>1$ have $s$ distinct prime factors. Keep the
two continuous shift axes as an unordered pair. On **one** simple
noninvertible line, $s-1$ binary answers recover the local theory.
This number of binary answers is optimal. There is no energy
measurement. When $N=1$ the circle is already determined.

The qualification about the axes matters. They name the same
momentum and winding directions at different prime orders. A bulk
can forget how to make this identification.

## The smallest example

Use $N=6$. Let $X$ be a simple noninvertible and let $U,V$ be
shifts by one sixth of a turn along the two axes. Ask just once

$$
                 X+XUV\ \stackrel{?}{=}\ XU+XV .
$$

Here products denote stacking and sums denote addition of physical
operators. For squared radius $6$, one shift fixes $X$, so the answer
is yes. At $3/2$ the answer is no. For instance take the standard
duality line. Its support in the second example is
$3\mid m,\,2\mid w$. On the state $(m,w)=(3,2)$ the two shifts
have phases $-1$ and $\exp(2\pi i/3)$. Both differ from one, and
$X$ carries the state to a nonzero state. Thus
$X(1-U)(1-V)\ne0$.

This is a test of **absorption**, the condition $XU\simeq X$.
It differs from asking whether $U$ commutes with $X$.

## Which shifts can a simple line absorb?

Use the [sewing and interface hypotheses](circle-defect-classification.md#the-experiment).
The circle has $R\ne1$, and the identity component of its invertible
symmetries is $T=(\mathbb R/\mathbb Z)^2$ with
$T_{u,v}|m,w\rangle=e^{2\pi i(um+vw)}|m,w\rangle$. Define

$$
 S_X=\{t\in T:X T_t\simeq X\},\qquad
 C[j]=\{u\in\mathbb R/\mathbb Z:ju=0\}
$$

where $C[j]$ denotes the order-$j$ subgroup of one circle.
The full list of possibilities for a noninvertible simple is

$$
 \begin{array}{c|c|c}
  & d_X^2 & S_X \\ \hline
  \text{every rational squared radius} & ab & C[a]\times C[b]\\
  \text{additional possibility if }a=p^2,\ b=q^2 & ab & C[p]\times C[q].
 \end{array}
$$

In the first row the standard duality line always realizes the
answer. It belongs to a finite subcategory. For the second row
we need only the upper classification. No assertion is needed
that every line generates a finite category.

For irrational $R$ this follows directly from the
[shifted sign classification](circle-defect-bulks.md#first-suppose-the-radius-is-irrational).
Every noninvertible simple has full support on
$a\mathbb Z\oplus b\mathbb Z$ and zero support elsewhere.

For rational $R=p/q$, $n=pq>1$, use the notation of the
[rotation proof](circle-defect-rotations.md#transport-to-radius-one).
The line is $X=V^\dagger U_g V$ where $V:R\to1$ and
$K=C[q]\times C[p]$ at radius one. A shift $t=(u,v)$ on the
source passes through $V$ as

$$
 \widehat t=((p/q)u,(q/p)v)\quad\bmod K.
$$

Choose arbitrary real lifts before multiplying. The formula
follows from the charge map $(m,w)\mapsto(qm/p,pw/q)$ on its
domain. In particular $V T_t\simeq U_{\widehat t} V$.

By rigidity the dimension of $\operatorname{Hom}(X,X T_t)$
counts common terms in $gK$ and $K g\widehat t$ at radius one.
Consequently

$$
 t\in S_X\quad\Longleftrightarrow\quad
 \widehat t\in (g^{-1} K g)K .
$$

If $g^{-1}Kg$ has no nonidentity element in the shift torus, then
$\widehat t\in K$. This gives $pu,qv\in\mathbb Z$, the second
row. Otherwise $g$ preserves both rotation axes as unoriented
lines, since every nonidentity element of $K$ projects nontrivially
in both factors. Simultaneous signs give invertible summands only.
Thus $g$ swaps the shift coordinates up to simultaneous signs.
By coprimality $(g^{-1}Kg)K=C[n]\times C[n]$, and membership
requires $p^2u,q^2v\in\mathbb Z$. This proves the first row.

In particular if we mark just one axis, and $r$ is the order of its
absorbed subgroup, the complete factor on that side is

$$
                         \gcd(N,r^2).
$$

The other side is obtained by division. This is because
$r\mid a\mid r^2$ on the first axis and $a$ is coprime to $b$.

## Reading the axes

A way to specify the extra information intrinsically is to keep
the topology of the identity component of the effective symmetry
group and the cyclic anomalies. Its connected circle subgroups
are given by primitive pairs $(j,k)$ of integers. The anomaly at
the order-$m$ generator in such a subgroup is
$\exp(2\pi i jk/m)$ by the [open phase](finite-shift-lattice.md#read-the-anomaly-with-two-open-intervals).
It is trivial for every $m$ exactly on the two axes. Thus no choice
between those axes is needed. This is extra information compared
to the unmarked bulk collection. We do not infer continuity from
the abstract list of finite groups.

With the axes supplied, fix a prime divisor $\ell_0$ of $N$. For
each other prime divisor $\ell$, put $m=\ell_0\ell$. Take $U,V$
of order $m$, one on each axis. The answer to the matrix test is
one bit. To see this, use the vacuum coefficient of $X$,

$$
              W(D_Y)=\lim_{t\downarrow0}[X,Y]_t
                     =\dim\operatorname{Hom}(X,Y).
$$

The four translates in the test are simple. If either shift fixes
$X$ then commutation of the shifts gives the equality. Conversely
if neither fixes $X$ then the right hand side has coefficient zero,
while the left hand side has coefficient at least one. This argument
applies equally to a single physical operator equation and to
isomorphism of direct sums. The same bit can be read as
$\dim\operatorname{Hom}(X,XU\oplus XV)$. Both cannot fix $X$
because the two stabilizer orders are coprime.

The list above shows that the answer is yes just when
$\ell_0\ell$ divides $a$ or $b$. Put the prime powers with answer
yes on the same side as $\ell_0$, and the others on the opposite
side. This recovers the unordered pair $\{a,b\}$. Every assignment
of the $s$ prime powers is allowed, up to exchanging sides. There
are $2^{s-1}$ possibilities with the same unmarked bulks. Any
binary decision tree needs at least $s-1$ answers in the worst
case. This counts answers given $N$ and access to the indicated
tests. It does not count the work of identifying the two axes,
producing the line or resolving a small signal.

## From the continuum test to a matrix calculation

Suppose the operators are given by a common open MPO rectangle with
a two-sided rank plateau at $(r,t)$. All four products use its
actual stacking operation. A relation on all positive words is
equivalent to its checks on lengths $1,\ldots,r$, because the
corresponding words span the simultaneous image. This is a test on
physical operators. To implement the absorption test in this
representation one needs a faithful realization of the relevant
relations, including the positive overlap separating different
translates. One cannot infer these hypotheses from a closed trace.

For instance on two states take $X=1$, $U=\operatorname{diag}(1,-1)$
and $V=\operatorname{diag}(-1,1)$. The equation passes, but neither
translation fixes $X$. The line in this toy example has no vacuum
coefficient with the required separation property.

There is a direct realization for the duality line. In testing
$X(1-U)(1-V)=0$ one can replace $X$ by $P=X^\dagger X/N$,
because their kernels are identical. This $P$ is just the average
of the shifts in $C[a]\times C[b]$. The
[two clocks](finite-shift-lattice.md#a-finite-mpo-inside-the-compact-rotor)
at order $N$ supply the whole calculation already on a single site.
In a joint eigenbasis the two shift phases are
$e^{2\pi i m/N},e^{2\pi i w/N}$ for all pairs modulo $N$, and

$$
 P|m,w\rangle=\mathbf 1_{a\mid m,\ b\mid w}|m,w\rangle .
$$

The equality is preserved under this replacement because every
pair occurs on the continuum circle too. If $P$ is supplied as a
matrix, the one-site test uses $P$ and two shifts. If it is
obtained from defect fusion, taking $X^\dagger X$ supplies $N P$,
so its normalization can even be omitted. Constructing a microscopic
tensor for every continuum line is not required for this example.
The physical calibration being used is that the observed support
is that of the duality line.

## Verification

[ChargeAxes](../../TNLean/Algebra/ChargeAxes.lean) proves the gcd
formula and uniqueness from the binary tests. In
[ChargeAbsorption](../../TNLean/MPS/Operator/Boundary/ChargeAbsorption.lean),
`MPOTensor.Rectangle.readsAbsorption_iff_onOneAxis` checks the
matrix implication from a common stacking coproduct, the rank
plateau, the vacuum coefficient and the cyclic stabilizer orders.
The calculation of those orders from the CFT and the counting lower
bound are mathematical arguments above.
