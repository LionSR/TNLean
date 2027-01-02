# The speed at the bottom of the critical spectrum

Use the infinite [Temperley–Lieb–Jones chain](tlj.md) at level $k\ge2$.
Let $p$ be the angle for translation by **one strand**, $q=2p$
the momentum for one ordinary site, and $E$ the energy above the
ground for $-\sum e_j$, with $e_j$ projections. Define

$$
        \lambda=\frac{\pi}{k+2},\qquad
        v=\frac{\pi\sin\lambda}{2\lambda\cos\lambda}.
$$

The proposed conclusion on the spectral **set** in the vacuum
representation is

$$
 \begin{aligned}
   S&=\{(E,q): E\ge f(q)\},\qquad -\pi\le q\le\pi ,\\
   v|\sin(q/2)|&\le f(q)\le v|q|/2,\qquad
   \lim_{q\to0}\frac{f(q)}{|q|}=\frac v2 .                      \tag{1}
 \end{aligned}
$$

Thus the only soft site momentum is zero. In single-strand distance
units the slope is $v$. This is the familiar velocity in the
projection normalization. We are deriving it as the slope of the
lower support without assuming isolated spinons or a conformal
field theory. The bounds allow a difference of order $|q|^3$.
They do not determine the exact dispersion at finite momentum.

The [charge argument](tlj_sectors.md) extends (1) to every simple
DHR sector with the canonical site shift.

## The two estimates needed

For the proof rescale to $K=(\delta/\sin\lambda)H_{\rm GNS}$,
$\delta=2\cos\lambda$, $a=\pi/\lambda$. Write $\epsilon$ for
energy in these units. [Periodic rows and the bulk limit](torus.md)
give

$$
                         K\ge a|\sin p|.
$$

The [weighted energy calculation](boost.md) gives unitaries $W(t)$
on the state representation. On $\psi_t=W(t)\psi$ use
$D(t)=\langle K\rangle_t$, $R(t)=\|K\psi_t\|^2$ and
$P=\sin(2p)/2$. For $0\le s\le t$ we have

$$
 \begin{aligned}
   D(s)&\ge e^{-a(t-s)}D(t),\qquad D(t)\ge e^{-at}D(0),\\
   R(s)&\le e^{2as}R(0),\\
   \langle P\rangle_t&\ge \langle P\rangle_0+
                         \int_0^t (D(s)-2R(s)/a)\,ds .
 \end{aligned}
$$

Physically the last line says that boosting changes the momentum
at a rate set by the energy. The energy itself can grow at most
at the rate fixed by the current bound. These two constraints
force low states near the lower line.

## A short variational argument

Take a unit vector supported in $0<\epsilon\le b$. Such vectors
exist at arbitrarily small $b>0$ by [bulk gaplessness](tlj.md).
Assume $\langle P\rangle_0\ge0$, replacing the vector by its
complex conjugate if necessary. The real height representation
induces an antiunitary commuting with $K$ and $U$ and reversing
momentum. Now $D(0)>0$ and $R(0)\le bD(0)$. The estimates give

$$
   \frac{\langle P\rangle_t}{D(t)}
        \ge\frac{1-e^{-at}}{a}-C_t b,\qquad
   \frac{R(t)}{D(t)}\le e^{3at} b .
$$

Suppose the ratios $\sin(q)/(2\epsilon)$ on the positive spectrum
were bounded by $c<1/a$ for $\epsilon$ sufficiently small. We can
take $c\ge0$. Since $P$ is bounded this gives the global form
inequality $P\le cK+C K^2$ for some $C$. Choose a fixed large $t$
with $(1-e^{-at})/a>c$, then send $b$ to zero, a contradiction.

Consequently there are spectral points $(\epsilon_j,q_j)$ with
$\epsilon_j\downarrow0$ and $\sin(q_j)/(2\epsilon_j)\to1/a$.
The lower bound forces $q_j\to0$ modulo $2\pi$ and we can take
$q_j>0$. For a fixed angle $q>0$ add the $j$-th point to itself
$\lfloor q/q_j\rfloor$ times by [neutral fusion](momentum.md).
Taking the limit puts $(a q/2,q)$ in the joint support.
Momentum reversal gives the other sign. Adding opposite momenta
gives all energies at zero momentum by sums and limits. Thus each
section is an upper ray, proving (1) upon undoing the rescaling.
Subadditivity and the upper bound also give global Lipschitz constant
$v/2$ in site units.

For example at $k=2$ one has $v=2$. In site units (1) reads
$2|\sin(q/2)|\le f(q)\le |q|$ as expected from the transverse
Ising chain. This example also detects a factor-of-two error if
one counts a shift by two strands as a shift by one.
