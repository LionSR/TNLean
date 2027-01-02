# A lower bound without any Bethe root assumptions

This is a standalone proof of the lower half of the
[Heisenberg ring estimate](xxx.md). Write $P$ for exchange on
two copies of $\mathbb C^2$ and $D=1-P$ for twice the singlet
projection. The length $N$ is even.

## 1. Two rows

Use the polynomial transfer matrix
$T(z)=\mathrm{Tr}_a\prod_{j=1}^N(P_{aj}-z\,1)$ with one auxiliary
spin $a$. Choose the orientation of the shift $U=T(0)$.
The sign of $p$ is immaterial. We have

$$
 [T(z),T(w)]=0,\qquad T(z)^*=T(1-\bar z),\qquad
 T'(0)T(0)^{-1}=-\sum_j P_{j,j+1}=-2H_N-N .                     \tag{1}
$$

For commutation use the checked local matrix
$R_i(z)=1-zP_i=(1-z)+zD_i$ where $P_i$ swaps adjacent factors.
The elementary identity
$R_1(w-z)R_2(w)R_1(z)=R_2(z)R_1(w)R_2(w-z)$ follows from exchange
squaring to one and the braid relation. Move the outside factor
through a pair of rows and take the auxiliary trace, first at
generic parameters. For the adjoint, transposing in the auxiliary
space reverses the order because entries on distinct physical sites
commute. The partial transpose of $P$ is the unnormalized maximally
entangled projector. Conjugating on the auxiliary space by
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
takes it to $1-P$. Each local factor thus contributes a minus sign
under crossing, which cancels for even length. For the derivative,
omitting one swap in the cyclic permutation is multiplication by
one nearest-neighbor exchange after the shift.

Put $a=1-z,\ c=1+z,\ Q_i=1-D_i/2$. For the two rows at $z,z+1$
the column on three factors, in the order physical then auxiliary
pair at entry and auxiliary pair then physical at exit, is
$M=R_2(z+1)R_1(z)$. Using $D_i^2=2D_i$ and
$D_iD_{i\pm1}D_i=D_i$ gives

$$
      D_1 M=acD_1D_2,\qquad Q_1M Q_2=-z C(z),\quad
      C(z)=Q_1(a-cD_2D_1)Q_2 .
$$

The auxiliary triplet cannot go to the singlet. The singlet block
is $-ac$ times the identity on the surviving spin since sliding a
normalized singlet past one spin has overlap $-1/2$. In a closed
row the triangular product contributes only the two diagonal blocks.
Calling the closed triplet row of $C$ by $F$ gives

$$
             T(z+1)T(z)=(1-z^2)^N1+(-z)^N F(z).                \tag{2}
$$

On $\mathrm{Re}\,z=-1/2$, the triplet map $C(z)$ has norm
$|3/2+i\,\mathrm{Im}\,z|$. Indeed on the joint kernel of $D_1,D_2$
it is $a$. On each paired two-dimensional space use two singlet
unit vectors of overlap $1/2$ after changing one sign. On the
respective perpendicular lines the scalar in these bases is
$-(a+3c)/2=-(2+z)$. This is the same modulus. Cutting the
triplet row, the norm of the product is at most the product of
the local norms. Closing sums three diagonal blocks in an orthonormal
auxiliary basis, at cost at most three. On $\mathrm{Re}\,z=1/2$
use $F(-\bar z)=F(z)^*$ from (1)–(2).

Use the scalar matrix elements of $(-z/(1-z^2))^N F(z)$ in the
strip $|\mathrm{Re}\, z|\le1/2$. They are bounded there by degree
and have a zero of order at least $N$ at zero. On both edges

$$
  |1-z^2|=|z|\cdot|3/2+i\,\mathrm{Im}\,z| .
$$

Thus every such matrix element between unit vectors has modulus
at most three on the edges and hence throughout by the maximum
principle. The disc map $\tan(\pi z/2)$ takes the middle line to
$i\tanh(\pi y/2)$ at $z=iy$. Apply the order-$N$ Schwarz lemma
after mapping to the disc. Using (2) gives for real $y$,

$$
    \left\|\frac{T(iy)^*T(iy)}{(1+y^2)^N}-1\right\|
                       \le 3|\tanh(\pi y/2)|^N .                \tag{3}
$$

This is the step that controls all states, whatever their description
in terms of roots.

## 2. A finite product that cancels the boundary growth

At first sight the right scalar to divide by on a strip looks
like a thermodynamic quantity. Here it is enough to use rational
functions. For any positive **odd** integer $m$ put

$$
 r_m(z)=\prod_{j=1}^m
     \left(1+\frac{z(1-z)}{j(j+1)}\right)^{(-1)^{j+1}} .
$$

This is symmetric and nonzero throughout $0\le\mathrm{Re}\,z\le1$,
since the numerator in each factor is $(j+z)(j+1-z)$. At $iy$
the squared modulus of one factor before taking its signed power is
$(1+y^2/j^2)(1+y^2/(j+1)^2)$. Everything inside the product
cancels in pairs, leaving

$$
  |r_m(iy)|^2=(1+y^2)(1+y^2/(m+1)^2),\qquad
  r_m'(0)=\sum_{j=1}^m\frac{(-1)^{j+1}}{j(j+1)}
                  \longrightarrow 2\log2-1 .
$$

There is only the inversion error in (3) left to cover. Divide the
row by $r_m(z)^N b(z)$ with $b(z)=1+\sqrt3\sin(\pi z)/N$.
On the strip $\mathrm{Re}\,b\ge1$. On the left edge, taking
$t=|\tanh(\pi y/2)|$, we have

$$
     |b(iy)|^2=1+3\sinh^2(\pi y)/N^2\ge1+3 t^N.
$$

Indeed $|\sinh(\pi y)|=2t/(1-t^2)$, and
$(N/2)t^{N/2-1}(1-t^2)\le1$ by the arithmetic-geometric mean
inequality on $1,t^2,\ldots,t^{N-2}$. Crossing treats the other
edge. The normalized row is contractive throughout by the maximum
principle. It decays at imaginary infinity at fixed $m,N$ by degree.

## 3. Compare the ends

By (1) all rows are commuting normal matrices. On a common eigenline
the normalized eigenvalue $f$ has $f(0)=e^{ip}$ and
$f(1)=e^{-ip}$. Its inward logarithmic slopes obey

$$
       -f'(0)/f(0)=f'(1)/f(1)=2E+N+N r_m'(0)+b'(0)=:D_E.
$$

In the upper half-plane variable $w(z)=e^{i\pi z}$ the two-point
Schwarz–Pick inequality says that the matrix with entries
$(1-f(z)\overline{f(v)})/[-i(w(z)-\overline{w(v)})]$ is positive
semidefinite. Take the two real arguments in the strip to $0,1$.
Both diagonal entries tend to $D_E/\pi$. The off-diagonal modulus
tends to $|\sin p|$. Thus $D_E\ge\pi|\sin p|$.
Let $m$ tend to infinity through odd integers and use
$b'(0)=\sqrt3\pi/N$ to get

$$
          E+N\log2\ge \frac\pi2|\sin p|-\frac{\sqrt3\pi}{2N}.
$$

## A sharper constant

The elementary correction $b$ above gives an error
$\sqrt3\pi/(2N)$ after taking the odd $m$ limit. Here is a direct
way to improve it.
Let $h$ be analytic with real part the Poisson extension from the
two edges of the same function
$B(y)=\tfrac12\log(1+3|\tanh(\pi y/2)|^N)$. Use the choice real
on the interval. By evenness $h$ is symmetric about $1/2$.
It extends across the endpoints by real analyticity of the data,
and $h(0)=h(1)=0$. The strip kernel gives

$$
    h'(0)=\frac\pi2\int_{\mathbb R}
       \left(\frac{1}{\cosh(\pi y)-1}+\frac{1}{\cosh(\pi y)+1}\right)
                 B(y)\,dy=O(1/N).                              \tag{4}
$$

Indeed $B$ vanishes to order $N$ at zero and the kernels are the
inward derivatives of the two Poisson kernels, obtained by mapping
to the upper half-plane with $e^{i\pi z}$. Substitution
$t=\tanh(\pi y/2)$ gives
$h'(0)=\tfrac12\int_{-1}^1(1+t^{-2})B(y(t))\,dt$.
In particular $0\le h'(0)\le\tfrac32((N-1)^{-1}+(N+1)^{-1})$.

Use $b=\exp h$ in the same proof. Its boundary modulus covers (3)
exactly. Its modulus is at least one throughout the strip, so the
growth condition remains valid. The slope bound now gives

$$
 E+N\log2\ \ge\ \frac\pi2|\sin p|-
                    \frac34\left(\frac1{N-1}+\frac1{N+1}\right).
$$

No infinite-volume Bethe ansatz is used. The [upper estimate](xxx_bethe.md)
uses real roots for a different purpose.
