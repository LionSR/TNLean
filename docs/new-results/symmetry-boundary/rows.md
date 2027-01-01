# Two transfer rows bound a physical excitation

Here is a finite-size momentum bound for the critical
[Temperley–Lieb–Jones Hamiltonian](tlj.md). The auxiliary line in
this calculation closes around a **periodic height path**. This is
a different sample from the [open strip](strip.md). Put
$\lambda=\pi/(k+2)$, $\delta=2\cos\lambda$, $k\ge2$.

Take all closed walks of even length $L\ge4$ on $A_{k+1}$. Use the
orthonormal walk basis, both starting parities, and all cyclic bonds.
Write $H=-\sum_i e_i$ with the cup **projections**, and $U$ for
rotation by one strand. For every common eigenvector, with energy
$E$ and $U$-eigenvalue $e^{ip}$,

$$
 \boxed{\quad E-E_{\min}\ \ge\
     \frac{\pi\sin\lambda}{\lambda\delta}|\sin p|-\frac{C_k}L .\quad}       \tag{1}
$$

The proof is on paper. The input from the Bethe ansatz is one
**bulk free energy**, with a rigorous proof by Duminil-Copin et al.
We do not assume a list of excited roots, absence of extra low states
or a conformal scaling limit.

Here is the short idea. An analytic transfer row interpolates
between $U$ and $U^{-1}$. Its logarithmic slopes at the two ends
measure energy. Two rows together have a vacuum channel and a
second channel. Bounding that second channel gives an almost
contractive interpolation. A contractive analytic function cannot
move from $e^{ip}$ to $e^{-ip}$ with arbitrarily small slopes.
The auxiliary estimates [normalize this row](row_scale.md) and
[control its ground slope](row_ground.md).

## The face convention

Let $g_a=\sin((a+1)\lambda)$ for height $a=0,\ldots,k$. The
positive Perron vector $g$ has eigenvalue $\delta$. On paths put
$D_i=\delta e_i$. It changes only height $b$ at position $i$,
between neighbors $a,c$. Its entry to $d$ is
$1_{a=c}\sqrt{g_b g_d}/g_a$. Write

$$
 R_i(u)=\sin(\lambda-u)\,1+\sin u\,D_i.
$$

For a face with bottom heights $a,b$ and top heights $d,c$ use
the entry of $R(u)$ from $abc$ to $adc$, zero for inadmissible
edges. Multiply the $L$ entries around a row to get $T(u)$.
Compare the standard face convention in
[Mercat–Pearce (3.1)](https://arxiv.org/abs/hep-th/0103232)
after reflection, a height gauge and the scalar $\sin\lambda$.

The row identities are

$$
 \begin{aligned}
 T(0)&=\sin^L\lambda\, U,\qquad T(u)^*=T(\lambda-\bar u),\\
 T'(0)T(0)^{-1}&=-L\cot\lambda-\delta H/\sin\lambda,\qquad
 [T(u),T(v)]=0 .
 \end{aligned}                                                     \tag{2}
$$

In the adjoint identity the face gauge factors telescope around the
cycle. The derivative inserts just one local generator in a shift.
For commutation, read two stacked faces from right to left as a map
on three successive steps. The input goes along the bottom and up
the right side, the output up the left side and along the top.
The map with lower parameter $u$ and upper parameter $v$ is
$R_2(v)R_1(u)$. The identity

$$
 R_1(v-u)R_2(v)R_1(u)=R_2(u)R_1(v)R_2(v-u)
$$

follows by expansion using $D_i^2=\delta D_i$ and
$D_iD_{i\pm1}D_i=D_i$. Slide the outside factor around the cycle
and cancel it at generic parameters. Continue analytically.
These are the usual face Yang–Baxter and crossing identities.
In particular all rows are normal and have a common orthonormal
eigenbasis, including $U,H$.

## A fusion identity with an error estimate

Set $a=\sin(\lambda-u), b=\sin u, c=\sin(\lambda+u)$.
With $P_i=e_i$, $Q_i=1-P_i$, the two faces for $v=u+\lambda$
give $M=(-b+cD_2)(a+bD_1)$ and

$$
        D_1 M=ac D_1D_2,\qquad
        Q_1 M Q_2=-b\,Q_1(a-cD_2D_1)Q_2 .
$$

The pair of vertical steps is split into its cup and complement.
The first identity says the complement cannot enter the cup.
The cup-to-cup block is $ac$ times the identity on the remaining
step, using the normalized cup with components
$\sqrt{g_b/(\delta g_a)}$ on $aba$. The second identity follows
by expanding and killing the forbidden turns. In a closed horizontal
contraction of such triangular matrices only the two diagonal
blocks survive. Thus with $C(u)=Q_1(a-cD_2D_1)Q_2$ on the complements
and $F(u)$ its closed row,

$$
       T(u+\lambda)T(u)=(ac)^L 1+(-b)^L F(u).                    \tag{3}
$$

In the cup term the top and bottom paths coincide, with the
one-dimensional vertical cup space contracted to one at the seam.
In particular there is no extra $\delta$. Equation (3) and crossing
give $F(u)^*=F(-\bar u)$ for even $L$.

On $\mathrm{Re}\,u=-\lambda/2$ the complementary local map has
norm $|\sin(3\lambda/2+i\,\mathrm{Im}\,u)|$. To see this, the
ranges of $P_1,P_2$ consist of pairs of isometric copies with mutual
overlap $1/\delta$, by cup contraction. On their joint orthogonal
complement the entry is $a$. On a paired two-dimensional space,
write $A,B$ for the cup vectors with overlap $r=1/\delta$.
Taking the input along $A-rB$ and the output along $B-rA$ with
unit normalization gives entry

$$
      -\frac{a+(\delta^2-1)c}{\delta}=-\sin(2\lambda+u).
$$

The two moduli coincide on this line. For the unfused row the local
eigenvalues are $\sin(\lambda\pm u)$, of equal modulus on the
imaginary axis. In both cases a row norm is at most a constant
depending only on $k$ times the product of the local norms. Indeed
cut at a fixed seam and fix the auxiliary path there. The open
product is a composition on the enlarged path space, compressed by
inserting and reading that seam vector. Sum over at most $(k+1)^3$
choices, using an orthonormal basis in the complement at fixed
end heights. The number of choices is independent of $L$.

The [strip maximum principle](row_scale.md) applied to $F$ now
gives, for a constant $C$ depending only on $k$,

$$
 \left\|\frac{T(iy)^*T(iy)}{|\sin(\lambda+iy)|^{2L}}-1\right\|
       \le C\,\left|\tanh\frac{\pi y}{2\lambda}\right|^L .        \tag{4}
$$

Only at bounded $y$ is the error exponentially small uniformly
in the size. The large-$|y|$ tail matters to the ground energy.

## Two slopes

By [normalization](row_scale.md) we have a positive-on-real,
nonvanishing, symmetric scalar $m_L(u)$ on $0\le\mathrm{Re}\,u\le\lambda$
such that $m_L(0)=m_L(\lambda)=\sin^L\lambda$ and
$T(u)/m_L(u)$ is contractive. Use any common eigenline and call
its normalized eigenvalue $f$. It is analytic up to $0,\lambda$,
and (2) gives

$$
 \begin{aligned}
 f(0)&=e^{ip},\qquad f(\lambda)=e^{-ip},\\
 -f'(0)/f(0)&=f'(\lambda)/f(\lambda)
      =L\cot\lambda+\delta E/\sin\lambda+m_L'(0)/m_L(0)=:D_E .
 \end{aligned}
$$

In the upper half-plane coordinate $w(u)=e^{i\pi u/\lambda}$,
the two-point Schwarz–Pick inequality is positivity of the matrix
with entries
$(1-f(u)\overline{f(v)})/[-i(w(u)-\overline{w(v)})]$ at two
interior points. Take the two points to $0,\lambda$ along the
real interval. The diagonal entries tend to $D_E\lambda/\pi$,
and the off-diagonal modulus to $|\sin p|$. Thus
$D_E\ge(\pi/\lambda)|\sin p|$.

The [ground slope estimate](row_ground.md) gives
$0\le D_{E_{\min}}\le C'/L$. Subtract and use
$D_E-D_{E_{\min}}=\delta(E-E_{\min})/\sin\lambda$. This proves
(1). In particular changing the scalar normalization of the row
has no effect once its finite-size ground slope is controlled.
