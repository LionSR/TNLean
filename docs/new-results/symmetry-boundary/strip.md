# How many levels fit below a given energy?

Take $2N$ fundamental strands of the unitary Temperley–Lieb–Jones
category at level $k\ge2$. Write $a$ for an allowed even endpoint,
$0\le a\le k$, and use
$\delta=2\cos(\pi/(k+2))$, $q=\delta^2$. The Hamiltonians are

$$
 V_a=\mathrm{Hom}(a,X^{2N}),\qquad
 H_a=-\sum_{i=1}^{2N-1}e_i\big|_{V_a},\qquad S_a=-H_a ,
$$

where $e_i$ is the **projection** onto the neighboring cup. Suppress
$N$ in the notation. Take $E_0=\min\operatorname{Spec} H_0$ and count
with multiplicity,

$$
 M_a(h)=\#\{j:E_j(H_a)-E_0\le h\}.
$$

## Statement

There are positive constants depending only on $k$ such that for
all large $N$ and all allowed even $a$,

$$
  c\sqrt{Nh}\ \le\ \log M_a(h)\ \le\ C\sqrt{Nh},
       \qquad C_0/N\le h\le c_0 N .                             \tag{1}
$$

The total ground state is simple and belongs to the vacuum block.
Every other energy is at least $E_0+c'/N$. In particular **each
fixed level in each block** lies at distance of order $1/N$ from
the ground, with the ground itself excepted. Constants in this last
statement may depend on the level. The [strip rates](rates.md) give
the ordering of the first gaps.

This is a paper argument. It gives the order of growth, with no
claim about the leading coefficient, conformal towers or convergence
of individual rescaled energies. It uses open ends. It does not
assign these levels to periodic translation or hoop sectors.

## A strip remembers a row of binary choices

Let a strip have width $N$ and imaginary duration $T$. The local
projectors give a random arrangement of planar loops. A connection
across a square has probability bounded below on each scale.
This has two uses.

* **Upper bound.** Cut a time cylinder in half. With probability
  at least $\exp(-C N/T)$ a barrier prevents all lines crossing one
  half. That half acts with rank one. The remaining matrix element
  is controlled by the ground state. This bounds the thermal trace.
* **Lower bound.** Divide an edge into order $N/T$ cells. In each
  cell join two small intervals or keep them separate. The opposite
  edge detects this choice with a fixed strength, whereas a distant
  cell detects it only weakly. The resulting evolved vectors require
  exponentially many dimensions. A time of order $T$ limits their
  energy to order $N/T^2$.

Thus $\log M$ is of order $N/T$ when $h$ is of order $N/T^2$.
The rest of the proof makes these two uses precise. For the underlying
probability estimates see [the crossing argument](crossings.md).

## The two descriptions of a strip

Write $F$ for the $N$ adjacent unnormalized cups. Each noncrossing
partition $u$ of the $N$ end sites gives a vacuum vector $|u\rangle$.
Wire each block by an external plane tree. Follow the two sides of
its thickening to obtain a pairing of the $2N$ tips. Every link
pattern arises this way. In a block with sites in cyclic order the
right tip of one is paired to the left tip of the next. This recovers
the blocks from the pairing, and both sets have the same Catalan
count. In particular $F$ has all sites separate. Let $W$ wire them
all. Link patterns span $V_0$ even in the unitary quotient. We will
never invert their Gram matrix.

Put $Z_{uv}(T)=\langle u|\exp(TS_0)|v\rangle$. Expand in ordered
events, each an elementary cup-cap with coefficient $\delta^{-1}$.
Events inside a site cut a vertical line, those between sites add a
bridge. Use a time origin at the bottom. Write $c,b$ for the counts
of cuts and bridges, and $r_u=N-\#u$ for the number of edges of
the exterior forest. With the upper and lower wirings $u,v$, the
number of loops is

$$
        2K_{uv}-N-c+b+r_u+r_v ,
$$

where $K_{uv}$ counts connected components after wiring. Indeed the
thin neighborhood of the graph has genus zero and Euler characteristic
$N+c-b-r_u-r_v$. Thus $Z_{uv}$ integrates

$$
             \delta^{-N+r_u+r_v}\,q^{K_{uv}-c}                  \tag{2}
$$

against the common ordered event measure. After normalization this
is the quantum random-cluster law with cut and bridge rates $1/q,1$
and the stated boundary conditions. For free ends this is
[Evans, §8, (28)–(29)](https://arxiv.org/abs/2611.27892). The
external trees account for all changes of normalization.

The largest eigenvector $\Omega$ of $S_0$ can be chosen as a
nonnegative linear combination of link patterns. Indeed use the
nonnegative action on the formal pattern space. Its Perron vector
survives the quotient since all pairings with $F$ are strictly
positive. Every physical eigenvalue occurs in the formal action
by surjectivity. Normalize $\Omega$ and put
$a_u=\langle u|\Omega\rangle>0$.

## A uniform comparison of boundary conditions

Let $\rho(T)$ be the smallest probability of no primal connection
from bottom to top, allowing arbitrary wiring **within** each end.
The event concerns paths inside the strip. Only its complement can
transmit a change at the bottom. We claim

$$
     \rho(T)^2 \ \le\
     \frac{e^{TE_0}Z_{uv}(T)}{a_u a_v}
     \ \le\ \rho(T)^{-2}.                                      \tag{3}
$$

For fixed $u$ the ratio $R_v=Z_{uv}/Z_{Fv}$ is the expectation
with top free and bottom $v$ of
$U=\delta^{r_u}q^{K_{uv}-K_{Fv}}$. This positive variable increases
with top connectivity. Thus $R_F\le R_v\le R_W$. Couple the two
extremes by exploring from the bottom. When the wired exploration
misses the top, top connectivities agree in the two samples.
Keeping only this event in the smaller expectation gives

$$
       R_F\ge \mathbb E_{F W}[U\,1_{\rm no\ crossing}]
           =R_W\,\mathbb P_{u W}({\rm no\ crossing})
           \ge \rho(T) R_W .
$$

The tilt by $U$ is essential. An absolute error here could swamp
an exponentially small matrix element. The ratio with bottom
$\Omega$ is a weighted average of the $R_v$ and equals $a_u/a_F$.
Thus every $R_v$ is within factors $\rho,\rho^{-1}$ of $a_u/a_F$.
Sum the inequalities in $u$ against the nonnegative expansion of
$\Omega$, using $\langle\Omega|\Omega\rangle=1$. This gives
the same factors for $e^{TE_0}Z_{Fv}/(a_F a_v)$. Multiplication
proves (3).

## Upper bound by closing time

The categorical trace is

$$
     Z_{\rm cyl}(T)=\sum_a d_a\operatorname{Tr}_{V_a} e^{T S_a}.
$$

Closing time gives an annulus, still of genus zero. Each closed
loop contributes $\delta$ including one winding around time.
The vertical lines now start as circles with Euler characteristic
zero, so the law has weight $q^{K-c}$. In particular any substrip
has the same local specification with free spatial sides.

Write $T=2s$. In the first half the probability of a horizontal dual
barrier is at least $b(s)$ from [the crossing estimates](crossings.md).
It prevents every through strand. Each resulting unnormalized diagram
$D$ is a positive multiple of $|v\rangle\langle u|$ in $V_0$ and
zero in the other blocks. By (3),

$$
    \operatorname{Tr}_{\rm cat}(D e^{sS})
       \le \rho(s)^{-2} e^{-sE_0}\langle\Omega|D|\Omega\rangle.
$$

Sum over the first-half event expansion restricted to this barrier.
Removing the restriction on the right only increases it, since the
ground expectation of every diagram is nonnegative. On the left
the second half was unrestricted. Since $\rho(s)\ge b(s)$,

$$
       e^{TE_0} Z_{\rm cyl}(T)\le b(s)^{-3}.                     \tag{4}
$$

For $s$ larger than a fixed microscopic scale and $s\le N$,
$b(s)\ge\exp(-C N/s)$. Since $d_a\ge1$, this gives
$\log M_a(h)\le Th+C' N/T$ whenever $M_a(h)>0$. For $s=L N$ with
a sufficiently large fixed $L$, $b(s)^{-3}\le3/2$. The vacuum
ground term alone contributes one. Thus the ground is unique
and every other level lies at least $\log(2)/(2LN)$ higher.

## Lower bound by reading the opposite edge

Take $T$ between a fixed large constant and a small multiple of $N$.
On each end choose $m$ identical cells. In a cell wire two disjoint
intervals separately, and join these two blocks if the bit is one.
All other positions in the cell are free. Give each interval
and the gap between them width a sufficiently large fixed multiple
of $T$. Leave a free buffer of width $L T$ between cells. Round all
widths to integers. For fixed large $L$ this permits $m\ge c_L N/T$
even reserving a fixed fraction of the strip for endpoint charges.

Write $u,v\in\{0,1\}^m$ for the two strings. For now put
$F(u,v)=\log Z_{uv}(T)$, allowing the same extra disjoint wirings
for a chosen endpoint on both ends. Take a mixed difference $h_{ij}$
in upper bit $i$ and lower bit $j$, leaving all other bits fixed.
This is the logarithm of $Z_{11}Z_{00}/(Z_{10}Z_{01})$ in these bits.

**A cell sees its own bit.** For an extra joining edge let
$w=1$ if its endpoints are already connected, $1/q$ otherwise.
By (2) adding it multiplies the integrand by $\delta w$.
When the two proposed edges join the same two distinct clusters
the second merge costs nothing. Hence in the $00$ law,

$$
 e^{h_{ij}}
   =\frac{\mathbb E[w_i w_j]+(q-1)q^{-2}\mathbb P(D_{ij})}
           {\mathbb E[w_i]\,\mathbb E[w_j]},
$$

where $D_{ij}$ is that parallel connection event. The first term in
the numerator is at least the denominator by positive association.
For $i=j$, run a primal crossing between each pair of facing wired
intervals and a dual crossing of the intervening free gap. These
three paths give $D_{ii}$. Their probability is bounded below uniformly
in all other bits by [the corridor estimate](crossings.md). Thus
$h_{ii}\ge b_0>0$ since $q>1$.

**The other cells contribute little.** For $i\ne j$, $h_{ij}$ is
the change in $\log\mathbb E w_i$ on adding bottom edge $j$.
Explore from the blocks of this edge in the more wired law. The top
test is unchanged if the exploration misses its two blocks. Between
the cells are at least $\lfloor c L\rfloor |i-j|$ disjoint free
corridors of width proportional to $T$. Each has a fixed conditional
chance of a vertical dual crossing. Such a crossing obstructs the
exploration since none of the exterior wires passes over a buffer.
Using $w_i\ge1/q$ gives

$$
                   0\le h_{ij}\le C e^{-c' L |i-j|}.
$$

Fix $L$ so the off-diagonal bounds in each row sum to at most
$b_0/2$. Change $v$ to $u$ one differing bit at a time on each
edge. The mixed difference on the whole rectangle is the sum of
the elementary ones, each with sign $(u_i-v_i)(u_j-v_j)$. Diagonal
terms have positive sign. Since $Z_{uv}=Z_{vu}$ this gives

$$
  \frac{Z_{uv}(T)}{\sqrt{Z_{uu}(T)Z_{vv}(T)}}
                    \le e^{-(b_0/4)\,d_{\rm H}(u,v)},             \tag{5}
$$

where $d_{\rm H}$ counts the differing bits. Comparing comparable
strings alone would not suffice for this estimate.

### Keeping a prescribed endpoint

For $a=2r$ reserve $r$ separately wired intervals in the extra region
with free gaps in between. Use the same widths as for a cell.
At each of these blocks open the outermost pairing arc into two
defects. Project the $a$ defects onto the simple $a$ by the
Jones–Wenzl projector. Call the vectors $|u;a\rangle$ and their
strip matrix elements $Z^a_{uv}$. No arc goes over a marked block.

For each plain diagram the value between the two open patterns is
zero unless all $a$ defects propagate. Indeed a turnback at either
end is annihilated. Otherwise they propagate in order and closing
the pairs adds $r$ loops. Thus

$$
             Z^a_{uv}(T)=\delta^{-r} Z_{uv}(T)
                    \mathbb P_{uv}(\text{all defects propagate}).
                                                               \tag{6}
$$

For a uniform lower bound choose vertical primal crossings at the
marks and dual crossings in their free gaps. They give distinct
clusters joining the corresponding marks. On each such cluster the
two opened arcs lie on the same outer boundary, exposed from the
top and bottom. Cutting those arcs leaves two through strands.
The corridor estimate gives probability at least $p_k>0$ for this
fixed number of crossings. Thus (5) holds for the open patterns
with the extra factor $p_k^{-1}$. The projection to a charge has
not required selecting a particular virtual amplitude in the bulk.

### Counting independent low vectors

Put $G_a=H_a-E_0$ and normalize each vector
$e^{-TG_a/2}|u;a\rangle$ to $\psi_u$. For the spectral projection
$P$ through energy $h=A N/T^2$ of $G_a$, the spectral theorem gives

$$
  \|(1-P)\psi_u\|^2\le
   e^{-Th/2}\frac{e^{TE_0/2} Z^a_{uu}(T/2)}
                  {e^{TE_0} Z^a_{uu}(T)}
  \le p_k^{-1}\exp\big((C-A/2)N/T\big).
$$

Use (3) with the **same** capped pattern at both times and (6)
with its probability bounded by one at $T/2$. Choose $A$ large
enough that each vector keeps at least half its squared norm.
Cauchy–Schwarz for the trace against
$\sum_u|\psi_u\rangle\langle\psi_u|$ yields

$$
  M_a(h)\ \ge\
  \frac{(\sum_u\|P\psi_u\|^2)^2}
       {\sum_{u,v}|\langle\psi_u,\psi_v\rangle|^2}
  \ \ge\ \frac{p_k^2}{4}
        \left(\frac{2}{1+\exp(-b_0/2)}\right)^m .                \tag{7}
$$

The last sum factors one bit at a time by (5). Now take
$T=\sqrt{AN/h}$. Increasing $C_0$ and decreasing $c_0$ in (1)
ensure the required range of $T$ and absorb the fixed prefactor
of (7). Together with (4) this proves (1).

For example, at each fixed positive resolution the logarithm of
the count is of order $\sqrt N$. In terms of the level number $j$,
the excitation energies are of order $(\log(1+j))^2/N$ up to
$j\le e^{c' N}$ for a sufficiently small $c'>0$, excluding the
single ground level. This follows by inverting (1) and using the
ground gap for bounded $j$.

Another consequence is a two-sided bound of order $N/T$ on
$\log\operatorname{Tr}_{V_a} e^{-T G_a}$ for $T$ above a fixed
constant and below a sufficiently small multiple of $N$. For the
lower bound take $h=b N/T^2$ in (1) and use
$\log M_a(h)-Th\ge(c\sqrt b-b)N/T$ with fixed small $b>0$.
The upper bound is (4). This estimate does not justify differentiating
error bounds to obtain a specific heat.
