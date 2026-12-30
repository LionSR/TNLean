## Keeping decaying modes

The sparse construction also applies directly to some finite-time
dynamics, with no spectral projection. Allow any directed graph on the
sectors, with one rectangular logical matrix $A_e$ per edge
$e:j\to i$. Several edges may connect the same ordered pair. Let the
sectors fill the bond space and assume $\sum_{e:j\to i} A_e^\dagger A_e=I$
for each source $j$, summing over all targets. The channel $F$ has Kraus
operators

$$
 K_{eab}=\sqrt{w_{ia}}\,S_{ia} A_e S_{jb}^\dagger .
$$

In (4) replace $U_i$ by $A_e$ and use a separate coupling for each edge.
Write $G$ for the resulting operation. We have $G\iota=F\iota$, and $G$
and $F$ give identical measured blocks on every input. In particular $G$
preserves trace. Since it reads only those blocks and $F$ has range in
$\operatorname{ran}\iota$, $G^2=GF=F^2$ and hence $G^n=F^n$ for $n\ge2$.
The cost is at most

$$
  L=\sum_{e:j\to i}(m_i+m_j-1).
$$

**Why this fits the coarse alphabet.** Suppose the $K_{eab}$ are linearly
independent. One can arrange this by choosing a minimal Kraus family for
each ordered pair of sectors, since different pairs of slices occupy
disjoint matrix blocks. Retain one noisy label $z_i$ per sector and let
$P_0$ project onto the corresponding logical copies. Assume the Kraus
span $S$ contains a matrix $X=P_0 X P_0$ invertible on $P_0$. Equivalently
the logical matrices, placed in their sector blocks, span a space
containing an invertible matrix. This includes a graph with a cycle cover
by invertible edges. The span can have **no** invertible element on the
whole bond space.

We claim $\chi(F^n)\ge L$ for every $n\ge1$. Let $K$ be the span of the
operators with $a=z_i$ or $b=z_j$. Counting the intersection once gives
$\dim K=L$. Every $Y\in K$ satisfies $(I-P_0)Y(I-P_0)=0$. Thus $YX=XY=0$
implies $Y=0$.

More generally suppose $\operatorname{rank}X^2=\operatorname{rank}X$
and no nonzero element of $K\subseteq S$ kills $X$ on both sides.
For $n\ge2$, map $Y\in K$ to $YX^{n-1}$. On its kernel map $Z$ to
$X^{n-1}Z$. This second map is injective since all positive powers of $X$
have the same kernel and image. The two images are disjoint. Indeed
$YX^{n-1}=X^{n-1}Z$ implies $YX^n=0$ by multiplying by $X$ on the right.
Rank stability gives $YX^{n-1}=0$. Both images lie in the span of words
of length $n$ with one letter from $K$ and all other letters from $S$.
Their dimensions add up to $\dim K$. Taking the above $K$ proves the
claim by $\dim S^n=\chi(F^n)$.

If $X$ also has maximal rank in $S$, the same proof works for **every**
$K\subseteq S$. Indeed $YX=XY=0$ gives $(X+Y)X=X^2$, so $X+Y$ has the
same image as $X$ by maximality. Now the image of $Y$ lies in both the
image and the kernel of $X$, whose intersection is zero. In particular
any example where the supplied root has larger Choi rank than a power
must lose matrix rank on squaring *every* maximal-rank element of $S$.

**A primitive example with a surviving qubit mode.** Use the six-cycle
$0\to1\to\cdots\to5\to0$ with noisy dimensions $(1,m,m,m,1,1)$ and
a qubit in each sector. At sector $5$ take the cycle edge or stay put
with probability $1/2$ each. Along every transition apply
$H(Y)=Y/2+\operatorname{tr}(Y)I/4$ to the qubit. Its Kraus operators
are the identity and the three Pauli matrices weighted by the square
roots of $(5,1,1,1)/8$. Multiply by the square root of the transition
probability. The identity edges along the cycle give the required
invertibility on $P_0$.

For large enough $n$ every pair of sectors is connected by a path of
length $n$. Each $H^n$ maps nonzero positive inputs to positive definite
outputs. Together with the positive noisy weights this proves
primitivity. The stationary sector probabilities are
$\pi=(1,1,1,1,1,2)/7$. With the Pauli matrix $\sigma_z$ we have
$F\iota((\pi_i\sigma_z)_i)=\iota((\pi_i\sigma_z)_i)/2$, a mode still
present at every finite blocking length.

A reachable ordered pair $(j,i)$ contributes $4m_i m_j$ to the Choi
rank, since $H^n$ has full Choi rank for all $n\ge1$. For $D=6m+6$,

$$
 \chi(F)=4(2m^2+2m+3),\qquad \chi(F^2)=4(m+2)^2,\qquad
 2(m+2)\le\chi(G)\le 4(6m+1).
$$

The lower bound holds for every square root by counting two-letter
words. For $m\ge3$ the supplied rank exceeds the coarse rank. A single
replacement lowers the quadratic cost to linear order while preserving
*every* power from two on. This family and its count are worked out here
on paper. The general graph theorem and the dimension bound are in Lean.
