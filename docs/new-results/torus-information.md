# How two windows certify a pure state

Suppose the physical spins of a sample are divided into two regions
$X,Y$. We have prepared a state on these spins, possibly mixed. We
can check a wide band around $X$ and a wide band around $Y$ against
the corresponding marginals of a gapped ground state on a square
torus. The bands can overlap. No single check need see the whole
sample.

**Conclusion.** If both checks pass with exponentially small full
trace error and the bands provide a macroscopic buffer, the entire
sample is exponentially close to one pure state. That pure state's
density matrix inherits every exact unitary symmetry of the physical
density matrix. Its spin alphabet is unchanged.

The two checks can use different embeddings of the same reference
torus. The sample can have a different geometry. The result says
nothing about the gap on the sample. Constructing such a sample is a
separate problem in the [comparison of square tori](https://github.com/LionSR/TNLean/pull/11733).
This is a finite-volume ingredient for
[Question 9 of Cirac, Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15).
It does not establish convergence in the side length.

## 1. Opening a square torus

Take $q\ge1$ and a unique normalized ground state $\Omega$ on an
$n\times n$ torus of $q$-level spins, $n\ge1$. Assume a gap of at
least $\Delta>0$. Each term is Hermitian and has nonempty support of
diameter at most $R$ in the cyclic sup distance $d$. The sum of
the term norms incident at any site is at most $J$. For all translates
of one $r\times r$ term of norm at most $J_0$, $1\le r\le n$, take
$R=r$ and $J=r^2J_0$. The bound counts the term once for each possible
offset. The proof also works without translation invariance.

Let $V$ be a product of cyclic intervals and $U\subseteq V$. The
intervals can wrap, and either one can be the entire cycle. Assume
$d(U,V^c)\ge s$ and that for every $t\ge1$ the set

$$
 \{x\in U:\text{some }y\notin V\text{ has }d(x,y)\le t\}
$$

fits into $k$ boxes of radius $Dt$. Their centers may depend on $t$.
Then for every $E\subseteq V^c$,

$$
 I_\Omega(U:V^c)\le C e^{-cs},\qquad
 \|\rho_{UE}-\rho_U\otimes\rho_E\|_1\le \sqrt{2C}\,e^{-cs/2}.
$$

The constants depend only on $q,R,J,\Delta,k,D$. At macroscopic
distance $n\le Ds$ one box suffices. For a tapered region that
approaches the boundary at a bounded number of points we can instead
take $s=0$ and obtain a constant bound.

The input is the [open-square information bound](information-near-points.md).
To apply it, choose a new order on each coordinate cycle. For the
interval $a,\ldots,a+w-1$ take the center $c=a+\lfloor w/2\rfloor$ and
list $c,c-1,c+1,c-2,c+2,\ldots$ until all sites have appeared.
Writing $j=(x-c)\bmod n$, the new index is

$$
 p(x)=\min(2j,2(n-j)-1).
$$

* Neighboring sites move at most two positions apart. A support of
  diameter $R$ has open-grid graph diameter at most $4R$. Terms with
  the same transported support can be summed. A site in that support
  witnesses the norm bound $J$. The change of basis preserves the gap.
* The interval becomes the prefix $0,\ldots,w-1$. For an inside
  point with offset $i=(x-a)\bmod n$, the distance to the new
  exterior is at least $\min(i+1,w-i)$. One of the old exterior
  neighbors $a-1,a+w$ is that close or closer on the circle.
  For a rectangle use one coordinate in which the other point
  lies outside.
* Consequently every close pair after the permutation gives an old
  close pair with the same interior endpoint, possibly a different
  exterior endpoint. The transported centers work at radius $2Dt$.
  This one-sided comparison suffices. The permutation can bring
  individual distant sites close together.

**Check by hand.** Take $a=5$, $w=4$. The following are the new
indices in order of the old coordinates $0,1,\ldots,n-1$.

| $n$ | Center | New indices | Interval in cyclic order | Their new indices |
| --- | --- | --- | --- | --- |
| 7 | 0 | 0, 2, 4, 6, 5, 3, 1 | 5, 6, 0, 1 | 3, 1, 0, 2 |
| 8 | 7 | 2, 4, 6, 7, 5, 3, 1, 0 | 5, 6, 7, 0 | 3, 1, 0, 2 |

On the seven-cycle the old site $6$ has exterior distance $2$.
Its new index is $1$, at distance $3$ from the first exterior
index $4$. Everyone stays on the original seven spins.

## 2. Looking only inside the window

Let $\psi$ be a pure state of the physical sample together with a
purifier $P$ made of any finite number of extra $q$-level spins.
The dimension of $P$ never enters the estimate. Suppose a physical
window $V'$ has marginal within $\delta$ of $\Omega_V$ in full trace
norm under a common labeling. Write $X$ for the part corresponding
to $U$. For either pure state the whole exterior includes any purifier.
Purity gives

$$
 I(U:V^c)=S(U)+S(V)-S(V\setminus U).
$$

Each entropy on the right is a property of the window. Restriction
cannot increase trace error. In natural units the entropy continuity
bound used here is $4\sqrt{\delta/2}(1+|V|\log q)$ per term. The
factor of two in the denominator converts full trace norm into
trace distance. By monotonicity,

$$
 I_\psi(X:P)\le I_\psi(X:(V')^c)
 \le C e^{-cs}+12\sqrt{\delta/2}(1+n^2\log q)=:b .
$$

## 3. Discarding the purifier

Do the same for the remaining physical region $Y$. Only the
interiors $X,Y$ must be disjoint. Since $XYP$ is pure,

$$
 I_\psi(X:P)+I_\psi(Y:P)=2S_\psi(P)=2S_\psi(XY).
$$

Thus the physical density $\rho$ has entropy at most $b$. Its
largest eigenvalue satisfies $\lambda\ge e^{-b}$ by the entropy
lower bound $-\log\lambda\le S(\rho)$. For $b<\log 2$ this
eigenvalue exceeds one half. Its unit eigenvector $u$ obeys

$$
 \|\rho-|u\rangle\langle u|\|_1\le 2(1-\lambda)\le 2b .
$$

The projection onto $u$ is the spectral projection of $\rho$ above
one half. Every operator commuting with $\rho$ commutes with this
projection. For a translation symmetry this gives exact invariance
of the density, allowing a phase on the vector. Every other test
already accurate to $\eta$ on $\rho$ is accurate to $\eta+2b$ on
the **same** $u$.

**Why two checks?** Put one Bell pair between $Y$ and $P$ with
$X$ pure and independent. Then $I(X:P)=0$ but the physical entropy
is $\log 2$. The second term contributes exactly $2\log 2$.

## Proof map

The namespace is `TNLean.PEPS.TorusInformation`. The
[entry point](../../TNLean/PEPS/Approximation/TorusInformation/Extraction.lean)
imports the results below.

| Step | Lean declarations |
| --- | --- |
| Order and clearance | `axis_dist`, `centered_lt`, `exterior_witness`, `Box.exterior` |
| Local terms and ground line | `LocalTerms.square`, `LocalTerms.collect_sum`, `IsTorusGround.open_square` |
| Cover and finite torus | `Covered.near`, `Covered.of_clearance`, `torus_information`, `torus_product` |
| Labelled trace comparison | `matches_iff`, `Matches.restrict`, `Matches.region_entropy` |
| Transfer | `exterior_identity`, `Matches.exterior`, `Matches.register`, `transferred_information` |
| Purifier | `register_identity`, `register_entropy` |
| One physical state | `largest_weight`, `eigenstate_error`, `eigenstate_commute`, `pure_replacement`, `extract_physical`, `replace_tests` |
