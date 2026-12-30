# How fast must the boundary interaction decay?

This note concerns the **uniform projection estimate** for arbitrary
attachments of a PEPS overlap. The distinction from a gap theorem about
a fixed translation-invariant tensor matters. A boundary can have
exponentially small long interactions and still give projections whose
defect tends to one.

We use the conventions in [A gap from the boundary of the overlap
alone](peps-one-boundary.md). On the virtual boundary of $Y$ let
$M^\dagger M=e^{2H}$ with $H=\sum_i h_i$ Hermitian and $h_i$ supported
on $S_i$. The scale here is the **half**-logarithm of the Gram matrix.
All norms are operator norms.

## Weighted support growth

For each cut, take an upward-closed family of admissible sets. Each
crossing term must have admissible support. Let $m(D)$ be monotone under
inclusion, with values in the nonnegative integers. Set $D_i=D\cup S_i$.
Suppose $a,\mu\ge0$ and, for each admissible $D$,

$$
 \sum_{i:S_i\cap D\ne\varnothing}\|h_i\|
    e^{(\mu+2a)(m(D_i)-m(D))}\le a m(D)+b. \tag{1}
$$

Also assume

$$
 \sum_{i\text{ crossing}} e^{(\mu+2a)m(S_i)+2b}\|h_i\|\le K . \tag{2}
$$

All admissible sets of size less than $N$ at one cut must fit inside
a neighborhood that misses the opposite attachment. The two neighborhoods
must be disjoint. Then the relative error of the product
$e^{2H_{LE}}e^{-2H_E}e^{2H_{ER}}$ is at most

$$
 \varepsilon=4K e^{4K} e^{-\mu N}. \tag{3}
$$

The size, admissible family and constants $a,b$ can vary between cuts.
The error uses the common upper bound $K$ and decay rate $\mu$. When
$\varepsilon<1$ this bounds the physical defect with exactly the same
constant.

### Proof

For $s$ any subset of the terms, define
$F_s(A,t)=e^{tzH_s}Ae^{-tzH_s}$, $H_s=\sum_{i\in s}h_i$, $|z|\le1$,
$0\le t\le1$. Let $u\subseteq s$ and suppose that every admissible
set containing the support of any term in $s\setminus u$ has size
at least $N$. The main estimate is

$$
 \|F_s(A,t)-F_u(A,t)\|
 \le W_D(t)\|A\|,\qquad W_D(t)=e^{\mu(m(D)-N)+2t(a m(D)+b)}
$$

for $A$ supported in an admissible $D$. Simultaneously bound $F_s$ alone
by the same expression whenever $m(D)\ge N$. In particular $N=0$ gives
the full norm estimate. To differentiate the difference, sum over $i\in s$
meeting $D$ and replace $A$ by $[zh_i,A]$. Use the difference for
$i\in u$ and $F_s$ alone otherwise. The latter is legitimate because
$m(D_i)\ge N$ in that case.

For a direct comparison, put $J=\sum_{i\in s}\|h_i\|$ and
$R_k(t)=2^{1-k}e^{4Jt}$. For $k=0$ both desired estimates hold with
$W_D+R_0$ in place of $W_D$. Assuming the estimates with $W_D+R_k$,
the derivative norm is bounded by

$$
 \left(2(a m(D)+b) W_D(t)+2J R_k(t)\right)\|A\|
  = (W_D'(t)+R_{k+1}'(t))\|A\| .
$$

This uses (1) and $W_{D_i}(t)/W_D(t)\le e^{(\mu+2a)(m(D_i)-m(D))}$.
The initial estimate holds for every $k$. The mean value inequality and
$k\to\infty$ prove the claim. This proof does not evaluate a series of
nested commutators.

For either cut write $X$ for the sum of uncut terms and $P$ for the
crossing terms. Apply the estimate to each summand of $P$. Truncation
to the neighborhood changes $A(t)=e^{tX}Pe^{-tX}$ by at most
$\delta=K e^{-\mu N}$, including omitted perturbation terms whose own
size is at least $N$. The full and truncated norms are bounded by $K$.
For $U(t)=e^{tX}e^{-t(X+P)}$ and its truncation $V(t)$ one has
$U'=-A U$ and $\|V(t)\|\le e^{Kt}$. Therefore
$\|(U-V)'\|\le K\|U-V\|+\delta e^{Kt}$ and
$\|U(1)-V(1)\|\le\delta e^K$. One can compare with
$(\delta+\xi)t e^{Kt}$ and let $\xi$ decrease to zero. In the
fixed-perturbation estimate in QICLean the corresponding upper bound is
$\delta e^{2K}$. Here both the generator and the perturbation change.

The argument also applies with reversed signs and with the opposite
attachment removed. The two resulting local approximants commute by
disjoint support. Substitute the norm bound $e^K$ and error $\delta e^K$
in the [relative product identity](peps-one-boundary.md#3-one-boundary-hamiltonian)
to obtain (3).

## Why a decay rate matters

Here is an analytic family with isometric end maps and an injective
middle tensor. Take an even number $n\ge4$ of qubits on a circle, with
the two attachment qubits $L,R$ opposite. Write the basis in order
$L,E,R$, where $E$ contains the other $n-2$ qubits. Let $H_0$ be a sum
of single-site fields with eigenvalues $\pm\omega$, favoring the bit
string $h=(1,0^{n-2},0)$, and put

$$
 u=(0,1^{n-2},0),\quad v=(1,1^{n-2},1),\quad r=(1,1^{n-2},0),\qquad
 w=(|u\rangle+|v\rangle)/\sqrt{2}.
$$

Their energies are $a=n\omega$ on $h$, $b=-(n-2)\omega$ on $u,v$ and
$c=-(n-4)\omega$ on $r$. For $0<\alpha<2\omega$ rotate $|h\rangle$
toward $w$ with sine $s=e^{-\alpha n}$ and positive cosine. Extend this
rotation $U$ by identity off their plane. Take

$$
 H=UH_0U^\dagger,\qquad M=e^{H_0}U^\dagger .
$$

Then $M^\dagger M=e^{2H}$, and $H-H_0$ is a **single** full-support
perturbation of norm $(a-b)s=2\omega(n-1)e^{-\alpha n}$. This follows
by subtracting two rank-one projections in the rotation plane.
The per-site incident strength tends to $\omega$. For every
$\lambda<\alpha$ the moment weighted by $e^{\lambda n}$ is uniformly
bounded. For the ordinary cyclic diameter $n/2$ this holds for every
$\lambda<2\alpha$ with weight $e^{\lambda n/2}$.

Use identity end tensors, extending the first and third spins in the
following formulas. The two constrained spaces contain respectively

$$
 x=|0\rangle M|u\rangle |1\rangle+|1\rangle M|r\rangle |1\rangle,\qquad
 y=|0\rangle M|r\rangle |0\rangle+|0\rangle M|v\rangle |1\rangle .
$$

Both vectors are orthogonal to every fully contracted column
$\sum_{l,r'}|l\rangle M|l,e,r'\rangle|r'\rangle$.
Indeed the only off-diagonal Gram entries can occur within
$\{h,u,v\}$, and none of those three strings has outer bits $(0,1)$.
The two terms involving $r$ have different outer bits from $r$ itself.

The Gram entry on $w$ is $(1-s^2)e^{2b}+s^2e^{2a}$, while that on
$(|u\rangle-|v\rangle)/\sqrt{2}$ is $e^{2b}$. Hence the physical defect
is bounded below by

$$
 \frac{|\langle x,y\rangle|}{\|x\|\|y\|}
 =\frac{T}{T+2(1+e^{4\omega})},\qquad
 T=e^{-2\alpha n}(e^{4\omega(n-1)}-1) .
$$

This tends to one. The large relative effect comes from mixing a tiny
fraction of the high mode into **two** low modes. Mixing it into only one
low mode would leave an appreciable contribution from the isometric
spectator at the high end.

The middle map can be placed on a single row of $(n-2)/2$ columns. Give
each column two exposed qubit legs and add the two attachment legs at the
ends. The diagonal factor $e^{H_0}$ is a product. The rotation is identity
plus at most nine product matrix units on the three strings $h,u,v$.
A sum of ten product maps is represented along the row by a virtual
label of dimension at most ten, copied across each column. Each column
has at most three output qubits, so a common physical dimension eight
suffices by padding. Rows above and below supply the exposed legs.
This realizes the obstruction with bounded local dimensions. The tensors
can vary with size. The calculation concerns a pair of large overlapping
regions and gives no gapless fixed-range bulk parent for a fixed tensor.

### Checks and scope

The weighted growth estimates and their implication for PEPS are in
[BoundaryExpansion](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryExpansion.lean)
and [BoundaryLocality](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryLocality.lean).
The rotation example is an analytic calculation in this note.
[The NumPy script](check-peps-one-boundary.py) separately constructs
the matrices, the two witnesses and the full physical images. For
$\omega=0.8$, $\alpha=0.75$ it gives

| $n$ | $\|H-H_0\|$ | witness | physical defect |
| ---: | ---: | ---: | ---: |
| 4 | 0.238978 | 0.417470 | 0.634532 |
| 6 | 0.088872 | 0.955507 | 0.976162 |
| 8 | 0.027762 | 0.998448 | 0.999176 |
