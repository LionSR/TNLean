# Normalizing the periodic transfer matrix

Keep the notation of [the transfer proof](rows.md). For a real
function $b(y)$ let $\mathcal P b$ be the harmonic extension to
$0<x<\lambda$ with the same values $b(y)$ on both vertical edges,
using $u=x+iy$. At the midline this is convolution by

$$
           P(y)=\frac1\lambda\operatorname{sech}(\pi y/\lambda).
$$

This follows by mapping to the upper half-plane with $e^{i\pi u/\lambda}$.
We use boundary data of at most linear growth with at most logarithmic
singularities. The extension is given by the Poisson integral.
For continuous data, comparison among functions of at most linear
growth follows by truncating the strip and using the positive harmonic
barrier $\epsilon\cos(\alpha(x-\lambda/2))\cosh(\alpha y)$ with
$0<\alpha<\pi/\lambda$. Apply this also to upper bounds on logarithms
of matrix elements. All transfer elements here are trigonometric
polynomials at fixed $L$.

## Why the competing channel is small

Write $b_j(y)=\log|\sin(j\lambda/2+iy)|$. For the complementary
row $F$ use the strip $|\mathrm{Re}\,z|<\lambda/2$. There

$$
 \left\|\frac{T(z+\lambda)T(z)}
      {[\sin(\lambda-z)\sin(\lambda+z)]^L}-1\right\|
       \le C\left|\tan\frac{\pi z}{2\lambda}\right|^L .           \tag{1}
$$

Indeed by the two-row identity the matrix inside the norm has a
zero of order at least $L$ at zero. Divide by the tangent power.
On either edge the tangent has modulus one. There $|\sin z|$
cancels one denominator sine in modulus, and the complementary
norm bound cancels the other exactly. The quotient is bounded
at imaginary infinity for fixed $L$ by the degrees of the local
trigonometric polynomials. Apply comparison to all unit-vector
matrix elements. At $z=iy$ this proves (4) of
[the transfer proof](rows.md).

## The scalar normalization

Let $r$ be the nonzero analytic function with
$\log|r|=\mathcal P b_2$, chosen positive on the real interval.
Write

$$
 B_L(y)=\tfrac12\log(1+C|\tanh(\pi y/(2\lambda))|^L),
 \qquad m_L=r^L\exp h_L,\qquad \mathrm{Re}\,h_L=\mathcal P B_L .
$$

Choose $h_L$ real on the real interval. The analytic choices exist
by harmonic conjugation, with the indicated normalization by evenness
in $y$. They are symmetric under $u\mapsto\lambda-u$. The boundary
data are real analytic locally since $L$ is even, so reflection
after subtracting local analytic extensions gives analytic
continuations through each finite boundary point. In particular
$m_L(0)=m_L(\lambda)=\sin^L\lambda$.

Equation (4) bounds the norm of $T/m_L$ by one on the left edge,
and the adjoint identity does so on the right. Comparison gives
contractivity throughout. Also

$$
  0\le h_L(\lambda/2)=\int P(y) B_L(y)\,dy
                         \le\frac{C'}{L+1}.
$$

Indeed with $t=\tanh(\pi y/(2\lambda))$ the probability measure
$P(y)\,dy$ becomes $2\,dt/(\pi(1+t^2))$ on $(-1,1)$.
This explains the order $1/L$ even though the inversion error
decays exponentially on each compact boundary interval.
