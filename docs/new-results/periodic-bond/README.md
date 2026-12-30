# The cost of closing a translation-invariant chain

Take one ring of $N>0$ sites. Its amplitudes $\psi(i_1,\ldots,i_N)$ are
unchanged by cyclic shifts. How large must complex matrices $A^i$ be to write

$$
\psi(i_1,\ldots,i_N)=\operatorname{tr}(A^{i_1}\cdots A^{i_N})?
$$

Write $D$ for the **least** such size. There is one tensor at every site.
It can change with $N$. All equalities below are exact, with arbitrary
complex entries, including singular matrices. The zero state has $D=0$.
We use unnormalized states. A nonzero overall scalar can be absorbed by
an $N$th root.

The W state illustrates the physical issue. The two virtual states of
an open chain can remember whether a particle has passed. Identifying the
ends takes a trace, which cannot see the transition between the two states.
On a ring a finite clock can enforce one passage around the chain. Its
optimal leading cost also controls the cost of closing a general cyclic
open chain.

## Results

Let $R_k$ denote the Schmidt rank of the first $k$ sites against the rest,
$R=R_{\lfloor N/2\rfloor}$, and $r$ the ordinary tensor rank, the least
number of product vectors in a sum for $\psi$. The sites of each product
may differ. Write $D_W(N)$ for the minimum periodic bond of the W state.
Put $W(d)=d(d-1)+1$ and $r_-=\max(r-1,0)$.

| Information about the ring | Conclusion |
|---|---|
| One excitation with equal amplitudes | $\sqrt N\le D_W(N)\le\sqrt N+N^{1/4+o(1)}$, hence $D_W(N)/\sqrt N\to1$ |
| Only the middle rank $R$ | Either $D\le R$ or $\sqrt{N/2}<D\le(2R^6+R^4)D_W(N)$ |
| $R_k\le K$ for $k\le\min(N,K^2+2K)$ | $D\le(2K^3+K^2)D_W(N)$, with the same lower alternative |
| An arbitrary site-dependent open chain of bond at most $K$ | The preceding bound applies, even with rectangular matrices |
| $N>2r_-^2$ | Translation permutes the terms of a shortest commonly normalized product sum and $D\le r$ |
| Every bipartition has Schmidt rank at most $K$ and $N\ge 2W(K)$ | Either $D=R=r\le K$, or $r>K$ and $\sqrt{N/2}<D\le(2K^3+K^2)D_W(N)$ |

Thus for fixed $K$ the worst-case dependence on length in the open-to-periodic
conversion is of square-root order as soon as $K\ge2$. The W family witnesses
it. The alternatives are **pointwise**. A family can switch between them,
even at arbitrarily late lengths. A bound on every bipartition is stronger
than a bound on cuts in one chosen ordering. For example the tensor with
four physical letters $A^{ij}=E_{ij}$ for $i,j=0,1$ is a ring of entangled
pairs. An interval with two endpoints cuts two pairs, so $R=4$ for $N\ge2$.
An alternating cut on an even ring cuts all $N$ pairs and has rank $2^N$.
The periodic bond remains two.

The [2007 construction](https://arxiv.org/abs/quant-ph/0608197)
(Theorem 3) uses $NK$ virtual states to mark the site of the cut.
The [review](https://arxiv.org/abs/2011.12127) asks for the optimal W cost
in Appendix A. The earlier general W bound in this library was $N<36D^3$.
Florido-Llinàs et al. study [exact MPS under permutations](https://arxiv.org/pdf/2410.19541)
in Definition 1 and Section VIII. Their arXiv Corollary 4 obtains
$\Omega(N^{1/(3+\delta)})$ for fixed all-cut bound and increasing tensor
rank. The last row gives matching square-root bounds once the tensor rank
exceeds $K$. The W lower-bound idea via primary projectors and the cyclic
clock were explored previously in project research. The proof below uses
finite-dimensional linear equations for completely arbitrary families
of matrices.

## 1. One excitation

### A mixed-moment obstruction

Let $X_s$ be an arbitrary family of $D$-by-$D$ matrices. Assume that for each
$s,t$ the sequence $\operatorname{tr}(X_s^k X_t^{N-k})$ has vanishing forward
differences at $k=0$ of every order $i>r$ through $N$. If $N\ge D^2+r$,
the set of values of $\operatorname{tr}(X_t^N)$ is finite.

To see this, fix $X=X_s$, $Y=X_t$. On the $D^2$-dimensional matrix space
put $T=L_X-R_Y$, $S=R_Y$, where $L$ and $R$ are left and right multiplication.
They commute. For $i+j=N$ the difference is

$$
\operatorname{tr}\big(S^j T^i(I)\big)
=\sum_{k=0}^i(-1)^{i-k}\binom ik\operatorname{tr}(X^kY^{N-k}).
$$

Split off the generalized zero eigenspace of $T$, of dimension $e$.
On its invariant complement of dimension $q=D^2-e$, $T$ is invertible.
For $0\le j<q$, $N-j\ge e$ and $N-j>r$. Thus the first $q$ moments
of $T^{-1}S$ against $T^N$ of the complementary part of $I$ vanish.
Cayley–Hamilton gives every later moment, in particular $j=N$.
This also holds when the complement is zero.

Write $P_X(\lambda)$ for the primary projection, zero at an absent
eigenvalue. On $P_X(\lambda) M_D P_Y(\mu)$, $T$ is $(\lambda-\mu)I$
plus a nilpotent. Only equal eigenvalues can contribute. We have proved

$$
\operatorname{tr}(Y^N)=\sum_{\lambda\in\operatorname{spec}X\cap\operatorname{spec}Y}
\operatorname{tr}\!\left(P_X(\lambda)P_Y(\lambda)Y^N\right).
$$

Suppose infinitely many diagonal traces are distinct. Keep one representative
per value and take a free ultrafilter on them. Let $C$ consist of eigenvalues
present on an ultrafilter-large set. At most $D$ values persist by finite
intersection. For fixed $Y$, the intersection with its finite spectrum lies
in $C$ for almost every $X$. Hence the displayed equation, with sum over $C$,
holds almost everywhere. It is linear in $(1,(P_X(\lambda))_{\lambda\in C})$.
Finitely many equations span all the equations indexed by $Y$. Intersect
their ultrafilter-large sets and set $Y=X$. The diagonal trace is now
$\sum_{\lambda\in C}m_\lambda\lambda^N$ with $0\le m_\lambda\le D$ integral,
a contradiction.

Equivalently, choose a largest common spectral subset $C$ occurring in
infinitely many representatives. On this subfamily each extra eigenvalue
is present only finitely often. The same argument works with finitely many
exceptions at each fixed $Y$. Neither continuity nor a generic Jordan
form is needed.

For binary amplitudes $f(k)$ depending only on excitation count, with
$f(k)=0$ for $r<k\le N$, take $X_t=A^0+tA^1$. By symmetry of the length-$N$ multilinear trace,
every order-$i$ difference above $r$ inserts $i$ copies of $(s-t)A^1$ and vanishes. If some
$f(k)\ne0$ for $1\le k\le N$, the diagonal trace is the nonconstant
polynomial $\sum_k\binom Nk f(k)t^k$. Its image is infinite. Therefore

$$
N<D^2+r.
$$

The W state gives $N\le D^2$. The same conclusion holds with any vacuum
amplitude. For a Dicke state with $0<k<N$, exchange the two symbols to
obtain $\max(k,N-k)<D^2$.

### A clock with a short tail

Choose $p>1$ coprime to $N$ and $1\le T\le N$ with $T\equiv N\bmod p$
and $N<(p+1)T$. Use $d=\max(p,T)$ states numbered from zero. The zero
letter advances one step, wrapping the last state to $d-p$. The one
letter takes only $T-1$ to zero. Every permitted edge has weight one.

A closed all-zero path would require $p\mid N$. Between consecutive ones
the distance is $T$ plus a nonnegative multiple of $p$. Thus $k$ ones
would imply $N=kT+jp$ and $k\equiv1\bmod p$. The length forces $k=1$.
That path is unique because a one fixes both endpoints of its edge.

For any $p>\sqrt N$ coprime to $N$, take $T=p+(N\bmod p)$ when $p\le N$,
and $T=N$ otherwise. Bertrand's postulate gives a prime between
$\lfloor\sqrt N\rfloor$ and twice that integer, including the upper endpoint.
If it divides $N=pq$, replace it by $p+q$, which is coprime to $N$ since
$q<p$ and $p$ is prime. This gives $d<6\lfloor\sqrt N\rfloor$.

To get leading constant one put $s=\lfloor\sqrt N\rfloor$, $M=s+1$,
$\delta=M^2-N$, $b=\lfloor\sqrt\delta\rfloor$, and $H=4^{\omega(N)}$,
where $\omega(N)$ counts the distinct prime factors. Every interval of
$H$ consecutive integers contains an integer coprime to $N$. Indeed,
inclusion-exclusion gives main term $H\prod_{\ell\mid N,\ \ell\ {\rm prime}}
(1-1/\ell)\ge 2^{\omega(N)}$ with error strictly below $2^{\omega(N)}$.
Also $H=N^{o(1)}$ by separating out the finitely many small primes.
Choose $p=M+j$ with $b<j\le b+H$ coprime to $N$. Since
$N\equiv j^2-\delta\bmod p$ and $0<j^2-\delta\le2bH+H^2$,

$$
D_W(N)\le s+1+b+H+2bH+H^2.
$$

The formal bound on the overhead $E=1+b+H+2bH+H^2$ is
$E^{4k}\le N^{k+1}$ eventually for each fixed positive integer $k$.
The ratio limit is also proved directly over the reals.

### One insertion closes a boundary

If $W^0,W^1$ realize W, the periodic product of
$W^0\otimes A^i+W^1\otimes B^i$ sums exactly the terms with a single $B$.
For cyclic amplitudes $\operatorname{tr}(CA^w)$ at length $N$, take
$B^i=CA^i/N$. Every position gives the same contribution by cyclicity.
The boundary may be arbitrary. Its removal costs a factor of $D_W(N)$.

For a cutoff $r>0$, take $A^0=I_r$, $A^1$ the upper nilpotent shift,
$B^0=f(0)E_{00}/N$ and $B^1_{j0}=f(j+1)/(j+1)$, with all other entries
zero. A word with $k>0$ ones has $k$ contributing positions. The trace
at each is $f(k)/k$ through $r$ and zero thereafter. This gives a
periodic bond below $6r\lfloor\sqrt N\rfloor$. For the Dicke vector
one can use $r=\min(k,N-k)$. This controls the exponent for a fixed
number of particles or holes. It does not determine the optimal cost
at finite density.

## 2. Uniform matrices from a few short cuts

This step explains why the W clock suffices for arbitrary site-dependent
open chains. Extend $\psi$ to a function $f$ on words by zero away from
length $N$. Write

$$
g_w(z)=f(wz),\quad H_j=\operatorname{span}\{g_w:|w|=j\},\quad
R_a g(z)=g(az),\quad L_u g(z)=g(zu).
$$

Then $\dim H_j=R_j$ for $j\le N$ and $H_j=0$ for $j>N$. Cyclicity gives
$L_u g_w=g_{uw}$, while $R_a g_w=g_{wa}$. The two actions commute.
An open chain of bond at most $K$ bounds every $R_j$ by $K$ by cutting
the matrix product at $j$.

It suffices to assume $\dim H_j\le K$ for $0\le j\le K^2+2K$.
We construct a subspace of functions closed under every $R_a$, containing
a function agreeing with $f$ **at length $N$**. On a space of dimension
$h$ this is a homogeneous open-boundary representation of size $h$.
Indeed, take the dual maps $R_a^*$ in a fixed basis, let the right vector
be evaluation at the empty word and let the left vector be evaluation
on the chosen function. The product reads the word in its original order.

### Find a repeated window

At each length choose the lexicographically first independent rows, in order.
Every contiguous subword of a chosen word is chosen at its own length.
If $g_v$ lay in the span of earlier rows, $g_{xvy}$ would satisfy the
same relation in the same order by prepending $x$ and appending $y$.
Let $H=K^2+K$ and take a chosen word $b$ at length $H$. Its $K+1$
windows of length $K^2$ include two equal words, since at most $K$ rows
are chosen at that length.

Write $b=xv$ with the first window starting at $v$. Let $p$ be the
distance to the second window and $u$ the initial $p$ letters of $v$.
Then $1\le p\le K$ and $v$ starts with $u^{K+1}$ by overlap.

### Return without an inverse

Let $U(z,j)$ be the span at length $j$ restricted to words starting with $z$.
At $j=|v|+p\le K^2+2K$ the spaces $U(u^i,j)$ decrease with $i$.
Some consecutive pair agrees for $0\le i\le K$. Set
$V_s=U(u^i,|v|+s)$ for $0\le s\le p$. We have

$$
R_a V_s\subseteq V_{s+1},\qquad
V_p=U(u^{i+1},|v|+p)=L_u V_0.
$$

On $V_0,\ldots,V_{p-1}$ read one letter at a time. On the last step
choose any linear lift of $R_a$ through $L_u$. The lift exists by the
displayed equality. If the lifted row is $y$ after $q$ complete periods
and $s$ further letters, then $L_u^q y$ is the true row since $L_u$
commutes with every $R_a$. This argument permits a kernel of $L_u$.
Start with $g_v$ and use the final functional $y\mapsto (L_u^q y)(x)$,
where $q=\lfloor(N-H)/p\rfloor$ for $N\ge H$. For an input $w$ of length
$N-H$ the answer is $f(vwx)=f(xvw)$. Thus $g_b$ has a continuation costing
at most $pK\le K^2$ dimensions.

### Combine the continuations

Sum over the at most $K$ chosen words at length $H$. The resulting stable
space has dimension at most $K^3$ and realizes every row of $H_H$ on the
required suffix length. Work backward. If the rows at cut $j+1$ are
represented, choose a linear lift of their restrictions into the stable
space. For each row at $j$ prescribe its empty-word value and send the
suffix starting with $a$ to the lift of its $R_a$ image. This adds at
most $\dim H_j$ dimensions and preserves stability. Cuts beyond the end
impose no conditions, so the argument covers $N<H$ as well. The total
cost is at most $K^3+HK=2K^3+K^2$. Removing the resulting rank-one or zero
boundary by one insertion proves the upper bound.

### One middle rank suffices

For $k\le L\le N-k$ one has $R_k\le R_L^2$. This is the interval case
of the [overlap inequality of Cadney et al.](https://arxiv.org/pdf/1308.0539)
(Theorem 1). Here is a direct proof. For each chosen prefix of length
$N-L$ split off its last $k$ letters, writing it $xy$. After appending
$L-k$ letters $z$, the new row $g_{xyz}=L_x g_{yz}$ belongs to $L_x H_L$.
Consequently $\dim H_{N-k}\le \dim H_{N-L}\dim H_L$. Use
$R_{N-i}=R_i$ by cyclicity, and take $L=\lfloor N/2\rfloor$.
All row dimensions are at most $R^2$.

## 3. Why no intermediate scale occurs

### Independent control of periodic blocks

Use the periodic canonical decomposition at length $N$, grouping blocks
equivalent up to a phase and a change of basis. Discard any resulting
coefficient that vanishes and every block whose period does not divide
$N$. Write the active blocks as $B_j$ of dimensions $d_j$, periods $p_j$,
coefficients $c_j\ne0$ and sector ranks $r_{j,u}>0$ for $u\in\mathbb Z/p_j$.
Their dimensions sum to at most the original bond. For a minimum representation
the sum is $D$, since each coefficient can be absorbed by an $N$th root.

For one block put

$$
L_j=\begin{cases}
 W(d_j)&p_j=1,\\
 \max(2d_j,\lfloor d_j^2/p_j\rfloor)-1 &p_j>1.
\end{cases}
$$

From this length on, its word space is the full space of maps with the
corresponding cyclic shift. The [word-space proof](../sharp-index-and-scaling.md)
counts the dimensions of all degrees in one period together. In particular
$L_j$ grows only linearly in $d_j$ when the period is proportional to $d_j$.

The joint space fills as soon as $n\ge L_j+\sum_{k\ne j}(L_k+d_j)$ for
each target $j$. Thus for $b>0$ blocks the sufficient length is

$$
T=\sum_j L_j+(b-1)\max_j d_j\le W(D).
$$

For no blocks put $T=0$. For the inequality, start with the largest
dimension and add the others one by one. Use $L_j\le W(d_j)$ and
$W(a+b)-W(a)-W(b)=2ab-1\ge a$ for $a,b\ge1$.

Test the joint word space by a tuple of dual cyclic boundaries $Z_i$.
Suppose the trace pairing vanishes on every word, yet $Z_j\ne0$.
For each competing block $k$ there is a linear combination $T$ of
words of length $L_k+1$ with $T_k=0$ and $T_j\ne0$. Otherwise the
length-$L_k+1$ ground space of $j$ would lie in that of $k$.
The periodic intersection property propagates this inclusion to all
larger lengths, contradicting overlap decay of inequivalent blocks.

Insert a word $w$ before $T$ so $Z_j B_j^w T_j\ne0$. Existence follows
from spanning over all lengths. A shortest such word has length $m<d_j$.
Fix a nonzero entry of the product and pair each prefix ending at position
$a$ with each suffix starting just after position $b$, for $0\le a,b\le m$.
The resulting matrix is triangular with that entry on its diagonal, since
$a<b$ shortens the word. It factors through $\mathbb C^{d_j}$, giving
$m+1\le d_j$. Multiplying the relation by $wT$ thus kills $k$ at a cost
of at most $L_k+d_j$ sites and keeps the target boundary nonzero.
After eliminating all competitors, $L_j$ sites remain, a contradiction.

### Measure the sectors with an actual cut

If $k,N-k\ge T$, apply simultaneous spanning on both sides. The physical
cut matrix now pairs the two complementary cyclic matrix spaces with
nonzero weights $c_j$. The pairing is nondegenerate, giving exactly

$$
R_k=\sum_j\sum_{u\in\mathbb Z/p_j}
 r_{j,u}\,r_{j,u+k}\ \ge\ \sum_j d_j=D.
$$

No common multiple of the periods was used. At the middle cut either
$D\le R$ or $N<2W(D)$. Combined with Section 2 this proves the two
pointwise bounds on $D$.

### Amplification on alternating intervals

Assume now that **all** bipartitions have rank at most $K$. We prove
$r=R=D$ at every length $N\ge H(D,K)$, where

$$
H(D,K)=\max\{2W(D),\min(2W(K),W(D)+6K)\}.
$$

This is at most $2W(K)$ when $D\le K$. With $D$ fixed the sufficient
length grows at most linearly in $K$. More generally if $r>K$, then
$N<H(E,K)$ for **every** representing bond $E$, since $H$ is monotone
in its first argument.

Suppose a sector has size $s\ge2$ in a block of period $p$. Let $a$
be the smallest sector size in that block. The cut at $W(D)$ gives
$D<K$ and $pa^2\le K$. Indeed, every summand in the rank formula is
at least its first factor and at least one inequality is strict.
In the selected block all $p$ summands are at least $a^2$.

Use a final interval of length at least $W(D)$ to isolate the target
sector and realize any matrix unit there. Earlier intervals only have to
act correctly on that sector. For these we can use length $L=pa^2$.
To see this, first realize the desired map at a sufficiently large
multiple of $p$. On each word, keep the rightmost $t$ letters mapping
the target sector to a smallest sector and the leftmost $p-t$ letters
returning from it. The middle acts inside the small sector. Compress
the $p$-site products there. They eventually span all $a$ by $a$
matrices, so we can replace the middle with $a^2-1$ such products in
linear combination. For $a=1$ the empty product suffices. For $a\ge2$
use $W(a)\le a^2-1$. This also gives $L\le\lfloor d_j^2/p\rfloor$.

Take the least $q$ with $s^{2q}>K$. The repeated intervals have total
length $C=2qpa^2$. We show that $W(D)+C\le H(D,K)$.

* If $2q<p$, then $C\le pa(pa-1)\le W(D)$.
* Otherwise $p\le2q$. For $q\le3$ we have $C\le6K$ directly.
  For $q\ge4$, induction gives $(2q)^2\le6(s^2)^{q-2}$, so that
  $C\le(2q)^2s^2\le6K$ by minimality of $q$. In this case $C\le K^2$
  as well. For $K\ge6$ use the linear bound. For $2\le K<6$, we have
  $2q\le K$ since $q=1$ for $K<4$ and $q\le2$ otherwise.
  Finally $D<K$ gives $W(D)+K^2\le2W(K)$.

The final interval has length $N-C$, a multiple of $p$ since the period
is active.

Split the first $2q$ intervals alternately between the two sides and put
the final interval on the first side. For row labels $(a_i,b_i)$ and
column labels $(c_i,d_i)$ in the sector, the trace of

$$
E_{0,a_1} E_{c_1,d_1} E_{b_1,a_2} E_{c_2,d_2}\cdots
E_{b_{q-1},a_q} E_{c_q,d_q} E_{b_q,0}
$$

is $\prod_i\delta_{a_i c_i}\delta_{b_i d_i}$. These interval tests act
independently on the two sides, so the physical cut has rank at least
$s^{2q}$, impossible. Therefore each sector has dimension one. Each block
is now a sum of $p_j=d_j$ product vectors related by translation.
It follows that $r\le D\le R\le r$, proving equality in the small case.

## 4. Why a short product sum closes at no additional cost

In the other direction suppose $N>2r_-^2$. Start with any shortest expansion
$\psi=\sum_{i=1}^r c_i\bigotimes_t v_i(t)$. Its summands are linearly
independent, each $c_i\ne0$, and no sum of two or more of these terms is a
single product. Each failure would shorten the expansion. Choose a common
covector $\ell$ nonzero on every factor, possible over the infinite field
$\mathbb C$ by avoiding finitely many proper hyperplanes. Normalize every
$v_i(t)$ to $\ell(v_i(t))=1$, absorbing all scalars into $c_i$.

### Few sites suffice to distinguish the terms

A test on sites $A$ is a linear combination of products of coordinate
readings on subsets of $A$. On the normalized terms this means contracting
every omitted site with $\ell$. Tests on disjoint sets can be multiplied.
Let $E_A\subseteq\mathbb C^r$ be the space of readings on the $r$ terms.
Given any $U$, there is $A\subseteq U$ with $|A|\le r_-$ and $E_A=E_U$.
The empty product already gives the constant reading for $r>0$.
Grow $A$ one site at a time while the dimension increases. When
no one site increases it, multiplying readings in $E_A$ by any coordinate
from $U\setminus A$ preserves $E_A$. This generates all of $E_U$.

For $U$ the whole ring the space of readings is full by independence.
Take $A$ with that property and choose $B\subseteq A^c$ of size at most $r_-$
with $E_B=E_{A^c}$. In particular, if two terms agree on $B$, they agree
on $A^c$.

### Match a separated translate

Translate the normalized expansion by $s$ sites, writing its factors as
$w_j$. The translated set $C$ of $A$ separates the $w_j$. Assume that
$C$ misses $A\cup B$. Fix a test $g$ on $C$ selecting $j$, meaning
$g(w_k)=\delta_{jk}$. The support $S=\{i:g(v_i)\ne0\}$ is nonempty since
$\sum_i c_i g(v_i)=c_j$. For $i\in S$ multiply $g$ by a test $f_i$ on $A$
selecting $i$ in the original expansion. Comparing the two expansions gives

$$
c_i g(v_i)=c_j f_i(w_j)\ne0.
$$

Multiplying also by an arbitrary coordinate test on $B$ now gives
$v_i|_B=w_j|_B$. Thus the $v_i$ for $i\in S$ all agree on $A^c$, where
$g$ has the same nonzero value $a$ on them. Testing $g$ together with
every word on $A$ gives, for any $i_0\in S$,

$$
\sum_{i\in S} c_i\bigotimes_t v_i(t)=
\frac{c_j}{a}\left(\bigotimes_{t\in A} w_j(t)\right)
\otimes\left(\bigotimes_{t\notin A} v_{i_0}(t)\right)
$$

in the corresponding site order. Minimality forces $S$ to be a singleton.
Its index $i(j)$ agrees with $w_j$ off $C$, by using $g$ together with any
one coordinate there. In particular it agrees on $A$. Every index occurs
because a selector $f_i$ on $A$ has nonzero total reading $c_i$.
Thus the matching is bijective. Comparing $f_i$ with and without one
additional coordinate recovers the coefficients and the factors on $C$.

At most $|A|\,|A\cup B|\le2r_-^2$ shifts fail disjointness. A single
good shift suffices. Its matching shows that $C$ also separates the
original terms. To transfer this property to the unit shift, evaluate
the $r$ original selectors on $C$ on the unit-shifted terms. If a linear
combination of these selectors vanishes there, multiply it by each of
the original selectors on $A$. The readings of the two expansions agree
after weighting and summing. Since each $c_i$ is nonzero, each coefficient
of the combination must vanish. The evaluation matrix is therefore
invertible. Thus $C$ separates the unit shift and we can match again.

We obtain a permutation $e$ with $c_{e(i)}=c_i$ and
$v_{e(i)}(t)=v_i(t+1)$. Distinctness gives $e^N=1$. Choose one $N$th root
$\alpha(c)$ for each coefficient value. The matrices

$$
A^a_{ij}=\delta_{e(i),j}\,\alpha(c_i)\,v_i(0)_a
$$

give exactly $\psi$ on taking the trace. This includes periodic product
patterns as well as translation-invariant products. The empty sum gives
the zero state separately.

Thus $D\le r$ when $N>2r_-^2$. Since $W(r)>r_-^2$ and every cut has
rank at most $r$, Section 3 with $K=r$ gives $D=R=r$ at $N\ge 2W(r)$.
For $N\ge 2W(K)$ with all cuts bounded by $K$, Section 3 proves equality
when $D\le K$, and this converse rules out $r\le K$ when $D>K$.

### A family on the large side

W has Schmidt rank at most two across every bipartition by putting the
excitation on the first or the second side. Its tensor rank is $N$.
Indeed for $N\ge2$, in any product expansion of W plus a vacuum amplitude,
choose one term with first-site one-coordinate nonzero. Contract there
with a covector $(1,\beta)$ killing that term. The result is W on $N-1$
sites plus a possibly different vacuum amplitude, giving the lower bound
by induction. A sum of $N$ product vectors realizes W.


## 5. Detecting a single excitation in a general background

Here are two settings where a local test decides which cost occurs.
Let a periodic tensor $T$ of bond $D$ reproduce the state on the ring.
Suppose a linear combination $x$ of words on $m>0$ sites obeys

$$
A(x)=0,\qquad
\sum_u x_u\psi(uv)=\operatorname{tr}(C A^v)
\quad(|v|=N-m),
$$

where $A$ has bond $h$ and the right side is nonzero for some $v$.
Then $N\le (mDh)^2$. Indeed, build a binary periodic tensor with a counter
of size $m$. When idle, a zero reads $\sum_i T^i\otimes\overline{A^i}$.
A one reads $T(x)\otimes\overline C$ and forces the next $m-1$ letters
to be zeros acting by the identity before returning to idle. A single
one has amplitude $\sum_v|\operatorname{tr}(C A^v)|^2>0$. Any two
allowed marks are disjoint and the second kills the residual background.
The vacuum amplitude can be anything. Apply Section 1. This tests the
original number of sites, even when $m$ does not divide $N$.

### Tangents of a normal MPS

Let the products of $A$ at length $L>0$ span all $h$-by-$h$ matrices,
$h>0$. Sum over one insertion of $B$ in the trace. A commutator gives
zero, and adding a scalar multiple of $A$ merely adds a multiple of the
original state. In these directions the cost stays bounded by $h$.
In every other direction, for $N\ge3L$,

$$
\sqrt N/(2Lh)\le D\le hD_W(N).
$$

To find the test, suppose every relation between length-$2L$ products
also holds between their derivatives in direction $B$. Then differentiation
at length $2L$ factors through a linear map $F$ on the matrices. Lift any
matrix $X$ linearly to length $L$ and differentiate the lift to get
$\delta(X)$. By the product rule

$$
F(XY)=\delta(X)Y+X\delta(Y)=\delta(XY)+XY\delta(I).
$$

Pairing with a lift of $I$ also shows independence from the chosen lift.
Thus $\delta(I)=cI$ is central and $\delta-c\,\mathrm{id}$ is a derivation
of a full matrix algebra, hence inner. Remove this commutator from $B$
to get $B'$. At length $2L$ the derivative is now $2c$ times the product.
Differentiate a word of length $2L+1$ grouping the first or the last $2L$
letters. Since length $2L-1$ spans, this gives
$B'^i X A^j=A^i X B'^j$ for all $X,i,j$, forcing $B'$ proportional to $A$
by comparing matrix entries. Outside these directions, a relation at
$2L$ therefore has nonzero derivative $C$. The remaining $N-2L\ge L$
sites detect $C$ by trace duality, giving the required test.

### A radical criterion for cyclic word functionals

Let the physical letters $a_i$ belong to a finite-dimensional unital complex
algebra $\mathcal A$ and let $\tau$ be linear with $\tau(xy)=\tau(yx)$.
Consider $\psi(w)=\tau(a^w)$. The regular action realizes the functional
by a boundary matrix, so $D\le(\dim\mathcal A)D_W(N)$ for every $N>0$.

Assume words of **one fixed length** $L>0$ span $\mathcal A$. This persists
at all larger lengths, by writing the identity as a sum of products and
absorbing all but the last factor into the preceding span. Put
$J=\operatorname{Jac}(\mathcal A)$ and $h=\dim(\mathcal A/J)$.

* If $\tau(J)=0$, the functional descends to the semisimple quotient.
  On each simple matrix summand a cyclic functional is a scalar times
  the trace. Absorb each scalar by an $N$th root and take a direct sum.
  A fixed bond suffices at every positive length.
* Otherwise choose the largest $k$ with $\tau(J^k)\ne0$, possible by
  nilpotence. Choose $z\in J^k$ with $\tau(z)\ne0$. The functional
  $y\mapsto\tau(zy)$ factors through $\mathcal A/J$ and can be read in
  its regular action. A length-$L$ expression for $z$ kills that action,
  and its residual is nonzero at any length at least $L$ by testing the
  identity. Thus $\sqrt N/(Lh)\le D$ whenever $N\ge2L$.

This distinguishes bounded cost even on an unbounded subsequence from
square-root growth. Mixed-length algebra generation alone would fail.
In $\mathbb C[\epsilon]/(\epsilon^2)$ the single letter $1+\epsilon$
generates the algebra, and extracting the coefficient of $\epsilon$ gives
$N$ at length $N$. Bond one suffices by taking an $N$th root, although the
functional sees the radical.


## 6. Proof entry points and reproduction

The following modules are relative to [TNLean/MPS](../../../TNLean/MPS).
Names in the last column use the `MPSTensor` namespace except for
`OBCChainTensor.exists_periodic_mpv_sqrt`.

| Result | Module | Main declaration |
|---|---|---|
| W obstruction | [LowerBound](../../../TNLean/MPS/Examples/Dicke/LowerBound.lean) | `le_sq_of_isPeriodicWState` |
| W leading constant | [Minimum](../../../TNLean/MPS/Examples/Dicke/Minimum.lean) | `tendsto_periodicWBond_div_sqrt` |
| Cutoff construction | [UpperBound](../../../TNLean/MPS/Examples/Dicke/UpperBound.lean) | `exists_mpv_eq_of_excitation_cutoff` |
| One boundary from short cuts | [Physical](../../../TNLean/MPS/Tensor/UniformBoundary/Physical.lean) | `exists_boundary_of_short_cuts` |
| One period | [CyclicThreshold](../../../TNLean/MPS/CanonicalForm/Periodic/CyclicThreshold.lean) | `cyclicWordSpanBound` |
| Simultaneous control | [QuadraticSeparation](../../../TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/QuadraticSeparation.lean) | `periodic_multiblock_simultaneous_span_of_budget` |
| Exact rank | [PeriodicBondGap](../../../TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/PeriodicBondGap.lean) | `cutRank_eq_sum_of_periods` |
| Length for rank equality | [AlternatingLength](../../../TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/AlternatingLength.lean) | `rankRigidityLength`, `exists_alternating_length` |
| Alternating intervals | [PeriodicProducts](../../../TNLean/MPS/ParentHamiltonian/BlockGroundSpace/Sector/PeriodicProducts.lean) | `IsBondMinimalAt.ranks_eq_of_all_cuts` |
| Translation of product terms | [Translation](../../../TNLean/MPS/Tensor/ProductRank/Translation.lean) | `ProductRank.Shortest.exists_translation` |
| Pointwise costs | [PeriodicCost](../../../TNLean/MPS/Examples/Dicke/PeriodicCost.lean) | `exists_minimal_mpv_of_middle_cut`, `exists_minimal_mpv_of_all_cuts`, `OBCChainTensor.exists_periodic_mpv_sqrt` |
| Tangents | [TangentLower](../../../TNLean/MPS/Examples/Dicke/TangentLower.lean) | `bounded_mpv_tangentMap_iff` |
| Cyclic words | [Radical](../../../TNLean/MPS/Examples/Dicke/Radical.lean) | `CyclicWord.bounded_mpv_iff_vanishes_jacobson` |

From the repository root, with the pinned Lean toolchain available, run
the following commands. The first import tests the full public interface.
The second only loads the proof data for the relevant modules and their
dependencies, keeping the axiom check within ordinary file-mapping limits.

```sh
scripts/lake_build_locked.sh
scripts/lake_build_locked.sh -- lake env lean --stdin <<'LEAN'
module
import TNLean
#check MPSTensor.tendsto_periodicWBond_div_sqrt
#check OBCChainTensor.exists_periodic_mpv_sqrt
#check MPSTensor.exists_minimal_mpv_of_middle_cut
#check MPSTensor.exists_minimal_mpv_of_all_cuts
#check MPSTensor.bounded_mpv_tangentMap_iff
#check MPSTensor.CyclicWord.bounded_mpv_iff_vanishes_jacobson
LEAN
scripts/lake_build_locked.sh -- lake env lean --stdin <<'LEAN'
import TNLean.MPS.Examples.Dicke.PeriodicCost
import TNLean.MPS.Examples.Dicke.TangentLower
import TNLean.MPS.Examples.Dicke.Radical
#print axioms MPSTensor.tendsto_periodicWBond_div_sqrt
#print axioms OBCChainTensor.exists_periodic_mpv_sqrt
#print axioms MPSTensor.exists_minimal_mpv_of_middle_cut
#print axioms MPSTensor.exists_minimal_mpv_of_all_cuts
#print axioms MPSTensor.bounded_mpv_tangentMap_iff
#print axioms MPSTensor.CyclicWord.bounded_mpv_iff_vanishes_jacobson
LEAN
for check in docs/new-results/periodic-bond/check_*.py; do
  python3 -B "$check" || exit 1
done
```

The Python scripts use exact arithmetic and the standard library. They
provide independent finite checks of the constructions.

* [check_excitations.py](check_excitations.py) checks the two clock choices
  through $N=100000$, all admissible small clocks through $N=12$, rational
  cutoff profiles and an explicit two-dimensional tangent example. It also
  tests the radical criterion in the algebra of two-by-two matrices over
  the dual numbers, including the induced test on the semisimple quotient.
* [check_boundary.py](check_boundary.py) constructs the return maps for
  sparse cyclic states, including maps with nonzero kernel. It checks the
  amplitudes on the support and the squared norm by a doubled contraction,
  which detects any spurious amplitude off the support. For ten examples it
  also closes the boundary with a clock and evaluates every periodic trace.
  These include signed rational states and a period-three return with a
  two-dimensional kernel.
* [check_sectors.py](check_sectors.py) checks joint spanning from $T=19$
  and 548 interval ranks on an example with periods one, two and three.
  It checks the length estimate for alternating cuts in 290,009 cases,
  physical alternating ranks on two examples and translation of a
  five-term product sum at $N=36,42,300$.

### Scope

These are bounds for exact complex representations at a specified length.
They impose no positivity, invertibility or canonical gauge on a proposed
competitor. They give no corresponding approximation obstruction. For
example W is a derivative of product states and is a limit of differences
of two product vectors. The finite-length optimum for W, the best dependence
on $K$ in the conversion, and smaller thresholds for the classification
remain open here.
