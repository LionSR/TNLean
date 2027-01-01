# What can prevent an approximate swap?

Two copies of a pure spin state $u$ occupy two identical rectangles.
Exchange the spins in a band between them. Far from the two cuts,
does the **joint** state of the retained spins change?

A [weak join](torus-preparation.md) already gives a positive
overlap after correcting the exchange at the two cuts. The
corrections may touch extra registers. Here we show that a large
change of the physical marginal forces a very particular excitation.
It has low energy in one copy, is orthogonal to $u$ in that copy
for *every* state of the other registers, and is visible in the
actual corrected exchange.

## Check the alternative on two spins

Use three levels per spin and set
$u=(|00\rangle+|11\rangle)/\sqrt2$. In the order of the four
physical sites, before and after swapping just the first site
of each pair the states are

$$
\begin{aligned}
 p &= (|0000\rangle+|0011\rangle+|1100\rangle+|1111\rangle)/2,\\
 v &= (|0000\rangle+|1001\rangle+|0110\rangle+|1111\rangle)/2.
\end{aligned}
$$

Their overlap is $1/2$. Retain all sites. The difference
$|p\rangle\langle p|-|v\rangle\langle v|$ has trace zero,
rank two and squared trace norm $4(1-1/4)=3$.

Project either pair back onto $u$. In both cases the result
on $v$ is $p/2$. Hence

$$
 w=(2v-p)/\sqrt3
$$

is a unit vector killed by both projections and
$\langle w,v\rangle=\sqrt3/2$. The single-site tests for
level two have zero energy on both $u$ and $w$.

For the local theorem take all tests on the right, none on the
left, constant anchor coordinate one, threshold one and
propagation range zero. The tests commute. At $t=8192$,
$\rho=1/8$, $\eta=0$ and $\alpha=1/2$, the proposed marginal
bound is $1$, smaller than $\sqrt3$. The residual conclusion
asks for energy at most $1/64$ and overlap at least $1/64$.
The displayed $w$ meets both bounds. This example tests the local
dichotomy. It has no unique ground line.

## The finite claim

Let $W=W^*=W^{-1}$ be the corrected exchange. Let $x$ be a unit
vector with physical marginal $|p\rangle\langle p|$ for
$p=u\otimes u$, and set $v=Wx$. Assume
$\langle v,x\rangle\ge\alpha>0$. For every joint observable
on retained spins, conjugation by $W$ is exactly conjugation by
the physical exchange $F$.

Start with effects $0\le a_i\le1$ on a single rectangle. Write
$E_S(y)=\sum_{i\in S}\langle y,a_i y\rangle$ and suppose
$E_{\rm all}(u)\le\eta$. Each test fails to commute with at
most $d$ others. Use the [overlapping bands](torus-sweep.md)
of anchors for $t>0$ round trips. Left tests miss the retained
sites. Right tests avoid both corrections, and each lies on one
side of the exchange.

For every $\rho>0$ at least one of the following holds.

1. The full trace norm between the retained marginals of $p$
   and $Fp$ is at most
   $4(\rho+2\sqrt{8t\eta})/\alpha$.
2. For one of the two slots $j$ there is a unit $w$, on all
   registers, for which
   $$
     P_jw=0,\qquad
     E^{(j)}_{\rm all}(w)\le
       \frac{2((d+1)^2/t+\eta)}{\rho^2},\qquad
     |\langle w,v\rangle|\ge\rho^2-\sqrt{2t\eta}.
   $$
   Here $P_j$ projects onto $u$ in slot $j$ and acts as the identity
   everywhere else. Only tests in that slot enter the energy.

## Why this works

**1. Look at one copy.** Denote its projection by $P$. Every
vector $Py$ with $\|y\|\le1$ has energy at most $\eta$. Each
right test on $v$ pulls back to its original copy or to the other
one on $x$. Both choices give the original expectation, so
$E_R(v)\le\eta$.

For a subunit vector $a$ orthogonal to the sector and of left
energy at most $4\eta$, the sweep $K$ of $t$ round trips gives

$$
 |\langle a,v\rangle-\langle a,Kv\rangle|\le2\sqrt{8t\eta},
 \qquad E_{\rm all}(Kv)\le(d+1)^2/t.
$$

**2. Preserve a detectable overlap.** Put $y=(1-P)Kv$.
If $\|y\|\ge\rho$, dividing by its norm gives the energy bound
by the parallelogram identity. For the overlap use $K\ge K^2$
and the gentle action of the filter on $PKv$,

$$
\begin{aligned}
 \mathrm{Re}\langle v,y\rangle
 &\ge \|Kv\|^2-\|PKv\|^2-\|(1-K)PKv\| \\
 &\ge \|y\|^2-\sqrt{2t\eta}.
\end{aligned}
$$

Normalization cannot decrease the absolute overlap. Otherwise
$\|y\|<\rho$, and orthogonality gives
$|\langle a,v\rangle|\le e:=\rho+2\sqrt{8t\eta}$.

**3. Center without combining the spectra.** Let $O$ be any joint
contraction on the retained physical sites. The projection onto both
physical copies compresses $O$ to its expectation. Thus

$$
 Ox-\langle x,Ox\rangle x
   =(1-P_0)Ox+(1-P_1)P_0 Ox.
$$

Each summand has norm at most one and left energy at most $4\eta$
in the relevant slot. In fact $O$ commutes with those left tests,
and $P_0$ commutes with all tests on slot one. Use step 2 twice.
If there is no residual, with $z=\langle x,v\rangle$ real,

$$
 |\langle Ox,v\rangle-z\langle Ox,x\rangle|\le2e .
$$

**4. Reflect the observable.** Try $O'=WO^*W$ as well.
It acts on the same retained sites, since there $W$ just exchanges
spins. The transitions $\langle O'x,v\rangle$ and
$\langle Ox,v\rangle$ are complex conjugates. Subtract the two
estimates and divide by $z\ge\alpha$. This bounds the difference
of the expectations of $O$ in $x,v$ by $4e/\alpha$. These are
exactly its physical expectations in $p,Fp$. Take the supremum
over joint contractions.

## Where the square gap enters

For a fixed translated $k\times k$ interaction with term norm
at most $J$ and gap at least $\Delta>0$ on the source square,
the construction chooses a single pure homogeneous rectangle
before the tested row band, sweep length or accuracy threshold.
It combines the weak joins with [positive patch tests](torus-constraints.md).
At truncation radius $d_*$ set $r=d_*+k$. The degree bound is
$d=(4r+1)^2$. With $2h$ rows on each side of a cut reserved
for the corrections, retain rows whose cyclic distance from
both cuts exceeds

$$
 2h+2r+4tr(d+1).
$$

The proof uses the minimum of the two distances, so a cut at
the periodic boundary has the same estimate. The constants,
aspect ratios, overlap and energy allowance appear in
[the uniform statement](../../TNLean/PEPS/Approximation/TorusSwap/Square.lean).
The allowance includes both the error of the source filter
and the strip mismatch, summed over the rectangle.

A gap on the intermediate rectangle is never assumed. The
unresolved step is to rule out the second alternative by using
the square gap and the recorded preparation. A general conclusion
about the thermodynamic limit or a uniform PEPS tensor would
require additional arguments.

## Proof map

All names below are in `TNLean.PEPS.TorusSwap`.

| Step | Compiled declaration |
| --- | --- |
| Low energy of a whole physical sector | `read_quiet` |
| Preserve visibility after filtering | `extract` and `SectorTests.element` |
| Center and reflect | `TestPair.transition` and `TestPair.reflect` |
| Remove the environment from joint observations | `joint_compress` and `FlatOn.agrees` |
| Route a test to one input copy | `FlatOn.routed` and `SpinTests.right_energy` |
| General two-copy dichotomy | `SpinTests.swap_or_residual` |
| Distance bands and actual preparation | `horizontal_tests` and `exchange_of_join` |
| From matched strips, then from a gapped square | `horizontal_swap` and `square_alternative` |
