# The speed bound for a charged insertion

A local field creating one charge need not be an observable in the
same chain. Here is a way to use finite propagation directly on its
two-point function. All statements in this section are paper arguments.

Use [the joint spectrum](momentum.md) in a simple **two-sided DHR**
sector $Y$ with conjugate $\bar Y$, in a line net with the separated
flip of [Jones, Lemma 3.7 and Theorem 3.13](https://arxiv.org/abs/2304.00068).
In particular one may take $B=D$ in the [charge calculation](charged.md).
Use a stationary translation-invariant vector and a bounded finite-range
interaction, with a common period as unit of distance. We require
positive energy for $Y,\bar Y$, as established there. The neutral
case is ordinary local propagation.

## Reversing the order

Use standard cups $R:\mathbf1\to \bar Y Y$ and
$\bar R:\mathbf1\to Y\bar Y$. For a local vector $x$ put
$x^\sharp=(\langle x|\otimes1)\bar R(1)\in\bar Y$, using the
right module inner product. This bounded antilinear operation takes
$a x b$ to $b^*x^\sharp a^*$. In particular it preserves localization.
By the conjugate equations and the definition respectively,

$$
 R^*(x^\sharp\otimes y)=\langle x,y\rangle,\qquad
 \bar R^*(y\otimes x^\sharp)=\langle y^\sharp,x^\sharp\rangle .
$$

For separated local vectors with $y$ to the right of $x$, the
braiding exchanging the two vectors gives

$$
       \langle x,y\rangle=\lambda_+\langle y^\sharp,x^\sharp\rangle,
       \qquad |\lambda_+|=1 .                                  \tag{1}
$$

Indeed the two evaluations after exchange have the same norm and
span a one-dimensional morphism space. The exchange on frame vectors
extends to localized vectors by balancing their local coefficients.
For the other ordering use the opposite braiding, giving a possibly
different $\lambda_-$. For the tensor unit this reads $x^*y=yx^*$.
There is no need to put both fields on a common physical boundary.

## Local propagation

Write $\beta_t x$ for the module norm limit of
$e^{it H_\Lambda} x e^{-it H_\Lambda}$ as intervals increase. We
recall the details that give this limit. For a local $y$ and an
observable $a$ supported on $I$, take the supremum of
$\|[y,\beta^\Lambda_t a]\|$ over $\|a\|\le1$ and both time signs.
Call it $F_t(I)$ for $t\ge0$. The ordinary commutator proof gives

$$
 F_t(I)\le F_0(I)+2\sum_{J\cap I\ne\varnothing}
                \|h_J\|\int_0^t F_s(J)\,ds .
$$

In fact only terms meeting $I$ enter the derivative of $a$. In
the differentiated commutator, evolution by their time-translated
sum is isometric on the module. The remaining terms give the
integral. At time zero the bound is $2\|y\|$ and it vanishes off
the support of $y$. Iterating over intersecting terms gives
$F_t(I)\le C\|y\||I|e^{-\mu(d(I,y)-ut)}$ for some $u,\mu>0$.
For example multiply each path of $m$ terms by
$e^{\mu(mR-d(I,y))}\ge1$ when it reaches $y$, where $R$ bounds the
term diameters. The sums of interaction norms at each subsequent
step are bounded by a constant, and the simplex contributes $t^m/m!$.

Compare two intervals by Duhamel's formula. Only terms straddling
the smaller interval can contribute, as all terms outside commute
with its evolved $y$. For such a term $h_J$, conjugate back to the
commutator of $y$ with $\beta_{-t}^{\Lambda} h_J$. This proves norm
convergence and an error at most
$C_y |t|e^{-\mu(r-u|t|)}$ for a truncation at distance $r$ from
the original support. Constants do not change upon translation.
The maps commute with $\sharp$ and, on the prepared vectors, implement
$e^{itK_Y}$. For the last claim one may expand at small $t$ by the
uniform local analytic-vector estimate in [the core proof](spectrum.md).
Agreement on a dense local set then extends by norm continuity in
the module variable and iteration.

Choose the conjugate lift on $\bar Y$ so that $\sharp$ intertwines
the shifts, using the cup. For self-conjugate charges this choice
on the second copy need not coincide with the first. For local $x$
let $\mu_x$ be the joint spectral measure of $x\otimes\Omega$ in
$Y$, and use $\check\mu_{x^\sharp}$ for the measure in $\bar Y$
reflected by $(E,p)\mapsto(-E,p^{-1})$. In the Fourier convention
$e^{itE}p^n$, set
$\nu_\pm=\mu_x-\lambda_\pm\check\mu_{x^\sharp}$. Take positive
$n$ to move right. For $\pm n$ large, truncate the evolution of
the shifted $x$ just before reaching the fixed $x$ and use (1).
This gives

$$
        |\widehat\nu_\pm(t,n)|
                \le C_x |t|e^{-\mu(|n|-u|t|)} .                  \tag{2}
$$

For the appropriate sign, the constant also covers the fixed
separation required to use the flip. The estimate uses only that
the *truncated* field remains on its original side. In a frame
expansion one can take the frame near that original support and
the coefficients in the truncation interval with a uniform collar.

## A test at zero energy and zero momentum

Suppose for one $x$ we have
$a_n=\langle x\otimes\Omega,U_Y^n(x\otimes\Omega)\rangle
\ge c n^{-b}$ real for all large positive $n$, with $c,b>0$.
Then

$$
                              (0,1)\in S_Y .                      \tag{3}
$$

Suppose instead that for some $g>0$ the spectral support with
$0\le E\le g$ avoids a neighborhood of momentum one. Choose a smooth
$\theta$ zero below $g/2$ and one above $g$. Then

$$
 \int\theta(E)p^n\,d\mu_x
          =\int\theta(E)p^n\,d\nu_+ = O_M(n^{-M})
$$

for every $M$. Positivity of the conjugate energy gives the equality.
For the estimate use Fourier inversion of $\theta'$ and integrate
from $0$ to $E$. The integrand then has the factor
$(e^{itE}-1)/(it)$. This interchange is justified by the first
absolute moment for local vectors. The constant term vanishes by
(1). On $|t|\le n/(2u)$ use (2), and outside use the rapid decrease
of the transform of $\theta'$ and bounded total variation.

Average $a_{n+j}$ with weights $2^{-n}\binom nj$ for $0\le j\le n$.
The high-energy part is still rapidly decreasing. In the remaining
part $p^n$ is multiplied by $((1+p)/2)^n$, exponentially small away
from one. This contradicts the lower bound $c(2n)^{-b}$. The argument
also works on a fixed progression by using that power of the shift.
The conclusion then refers to momentum for the longer period.

The speed estimate (2) also bounds the [shape of the spectral edge](edge.md).
