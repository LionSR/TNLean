# Why the real roots give an actual triplet

We spell out the finite input to [the upper bound](xxx_bethe.md).
Let $m=N/2$ or $N/2-1$. Write

$$
 p(x)=2\arctan(2x),\quad \theta(x)=2\arctan x,\quad
          Np(x_j)-\sum_k\theta(x_j-x_k)=2\pi I_j .              \tag{1}
$$

The $I_j$ are strictly increasing, all congruent to $(m-1)/2$
modulo one, and $|I_j|\le(N-m-1)/2$.

## Existence, with no convexity assumption

Let $P,\Theta$ be primitives of $p,\theta$ vanishing at zero.
Minimize on $\mathbb R^m$ the smooth function

$$
      N\sum_j P(x_j)-\sum_{j<l}\Theta(x_j-x_l)
                                      -2\pi\sum_j I_j x_j .
$$

Here $P(x)\ge\pi |x|-C\log(2+|x|)$ and
$\Theta(x)\le\pi |x|$. By the triangle inequality the linear
coefficient remaining at infinity is at least
$\pi(N-(m-1)-2\max_j |I_j|)\ge2\pi$. Thus at each fixed size
there is a minimizer. It must be ordered by the linear term,
and the stationarity equations (1) preclude repeated roots.
Uniqueness is unnecessary. Exponentiating gives

$$
 \left(\frac{x_j+i/2}{x_j-i/2}\right)^N
           =\prod_{l\ne j}\frac{x_j-x_l+i}{x_j-x_l-i}.            \tag{2}
$$

## Checking the transfer eigenvalue

Use the homogeneous spin-$1/2$ theorem of
[Mukhin–Tarasov–Varchenko, §§1, 2 and 12](https://arxiv.org/abs/0706.0688).
For precision we use their **count of polynomial pairs** and the
forward eigenvalue statement, as follows. In the subspace of
highest weights of spin $N/2-m$ the transfer
$\mathrm{Tr}_a\prod_{j=1}^N(u+P_{aj})$ has a simple joint spectrum.
Equations (1.6), (12.2), Theorems 12.1.1–12.1.2, Theorem 12.6.1
and §12.8.1 there give the following finite argument.

* Each eigenvalue polynomial $B(u)$ has two monic solutions $f,g$
  of $u^N f(u)-B(u) f(u-1)+(u+1)^N f(u-2)=0$ of degrees
  $m,\tilde m=N+1-m$, using $g$ for the other solution.
  Set the coefficient of $u^m$ in $g$ to zero by adding a multiple
  of $f$. The transfer normalization here comes from the evaluation
  module $1+P/u$ after multiplication by $u^N$.
* Subtraction gives
  $f(u)g(u-1)-f(u-1)g(u)=(m-\tilde m)(u+1)^N$,
  by the first-order recursion and leading term. Distinct
  eigenvalue polynomials cannot give the same pair since $f$
  determines $B$. There are $\binom Nm-\binom N{m-1}$ eigenlines
  and exactly that many such pairs. Thus **every** normalized
  pair gives an eigenvalue.

Here is the pair for (2). Put $t_j=-3/2-i x_j$ and
$f(u)=\prod_j(u-t_j)$. In their polynomial convention (1.2)
this substitution gives

$$
 (t_j+2)^N\prod_{l\ne j}(t_j-t_l-1)
    =(t_j+1)^N\prod_{l\ne j}(t_j-t_l+1).
$$

The simple poles of $(u+1)^N/(f(u)f(u-1))$ at $t_j,t_j+1$
therefore have opposite residues. There are no coincidences
since the roots $x_j$ are distinct and real. By partial fractions
this rational function is $A(u-1)-A(u)$, where $A$ has simple poles
only at the $t_j$ and a polynomial part of degree $N-2m+1$.
Indeed the difference of two consecutive simple fractions accounts
for each pair, and every polynomial has a polynomial discrete
primitive. Multiply $fA$ by $m-\tilde m$ to make it monic, and
adjust the $u^m$ coefficient. This is the required $g$.

Hence the corresponding $B$ is realized in total spin $N/2-m$.
Evaluating its difference equation at zero and differentiating gives

$$
     e^{ip_{\rm ring}}=B(0)=
               \prod_j\frac{x_j+i/2}{x_j-i/2},\qquad
     E=\frac12\left(\frac{B'(0)}{B(0)}-N\right)
             =-\sum_j\frac{1}{2(x_j^2+1/4)}.                    \tag{3}
$$

The energy formula follows also by deleting one permutation in
the transfer at zero. Reversing the product reverses momentum
and leaves energy unchanged. This route does not infer that a
formal wavefunction is nonzero solely from solving logarithmic
equations.
