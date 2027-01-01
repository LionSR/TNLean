# Critical Temperley–Lieb–Jones chains

Here is a spectral application where the calculation of absorbed
charges is **already in the literature**. No classification of the
representations of the affine Temperley–Lieb algebra is needed beyond
that input.

Fix an integer $k\ge2$, set $\delta=2\cos(\pi/(k+2))$, and let $X$
be the fundamental strand in the unitary Temperley–Lieb–Jones category
at this parameter. Use its even category $\mathcal C_k$, with site
$Y=X\otimes X$. Write $e_i$ for the **projection** on the cup channel
of neighboring strands, so that $e_i e_{i+1} e_i=\delta^{-2}e_i$.

## Two spectral conclusions

**Bulk.** In the representation of the state $\omega_k$ selected by
the open vacuum blocks, the GNS Hamiltonian $K_k$ of $-\sum_i e_i$
has spectrum $[0,\infty)$. This is an assertion about the spectral set.

**Finite chain.** On the open vacuum block of $2N$ strands let

$$
 V_N=\mathrm{Hom}(\mathbf1,X^{2N}),\qquad
 H_N=-\sum_{i=1}^{2N-1}e_i\big|_{V_N}.
$$

For every fixed energy $a\ge0$, resolution $\varepsilon>0$ and
integer $r\ge1$, **at least $r$ eigenvalues** of $H_N-E_1(H_N)$
lie in $(a-\varepsilon,a+\varepsilon)$ for all sufficiently large
$N$. In particular, counting multiplicities in increasing order,

$$
              0<E_{r+1}(H_N)-E_1(H_N)\longrightarrow0
               \quad\text{as }N\to\infty .
$$

Positivity is asserted once $\dim V_N\ge r+1$. These are excitations
within the same vacuum block. Changing the endpoint charge is
unnecessary.

## Source input and proof

Use [D. E. Evans, arXiv:2611.27892](https://arxiv.org/abs/2611.27892),
with exactly the normalization and choice of intervals of §§7–8.

* Section 8.1 gives simple finite-volume ground vectors. In the path
  basis of the graph $A_{k+1}$ the sum of the $e_i$ is nonnegative
  and irreducible by lowering successive peaks. The path count grows
  unboundedly, already by concatenating the two length-four excursions
  $12121$ and $12321$ and adding a final pair if needed.
* Proposition 8.5 gives convergence on each fixed bulk interval.
  In the proof of Proposition 9.2 the vacuum projection of $K_k$
  is rank one by imaginary-time mixing.
* Theorem 11.4, also stated as Theorem 1.2, gives a pure ground state
  invariant under shift by one $Y$ site and internal end
  $A_{\omega_k}=\mathbf1$. Section 12 explicitly leaves the spectral
  implication for $k\ge3$ outside that calculation.

As in Evans §7 the object $Y$ contains the unit and generates
$\mathcal C_k$. A fixed power of $Y$ contains all simples. The net
on these blocks is the same infinite net by cofinality. Its global
dimension is strictly greater than one since the even labels include
at least $0,2$. Each projection acts within one or two $Y$ sites. All
the hypotheses of [the infinite-chain theorem](infinite.md) hold.
Its short case $A=\mathbf1$ proves conclusion 1.

For conclusion 2 take $r$ orthonormal vectors in the spectral
subspace of $K_k$ within $\varepsilon/8$ of $a$. This subspace
is infinite dimensional, since the spectrum contains an interval.
Approximate these vectors in graph norm by $\pi(b_i)\Omega$ with
$b_i$ localized in a common interval, using the analytic core in
[the finite band proof](spectrum.md). Take sufficiently close
approximants so their Gram matrix exceeds $\frac34 I$ and the Gram
matrix of their residuals at $a$ is below $\frac18\varepsilon^2 I$.
For fixed $r$ this follows by continuity in matrix norm.

Use these same $b_i$ on the finite ground vector. For large $N$ the
residual for $H_N-E_1(H_N)$ on such a vector is simply
$([\mathcal H,b_i]-a b_i)$ applied to the finite ground vector. Its
support stays in a fixed bulk interval. Therefore both Gram matrices
converge by Proposition 8.5. Eventually the first exceeds $\frac12 I$
and the second lies below $\frac14\varepsilon^2 I$. On the resulting
$r$-dimensional span the residual norm is strictly less than
$\varepsilon$ times the norm of every nonzero vector. Projection
to the claimed energy interval is injective on this span, as required.

For the levels near zero alone there is a separate proof by the
[finite band theorem](spectrum.md) with unit cap. On each residue
class of $N$ include the bounded remaining sites at one end by
bending them into a fixed cap. This proof uses no conclusion on
the infinite-volume spectrum.

The infinite-volume argument also excludes a positive gap above a
finite vacuum space for any **other** periodic, bounded finite-range
interaction in this net having the same ground state. The finite-band
obstruction likewise applies to other interactions with this low-energy
limit. Identifying the ground state after perturbation is a separate
problem.

## Scope

These are paper deductions using the cited pure-state and internal-end
theorems as inputs. We have not formalized or independently reconstructed
their loop estimates. The physical critical behavior has long been
studied, including [Feiguin et al.](https://arxiv.org/abs/cond-mat/0612341)
for the golden chain. We make no claim of first predicting criticality,
of a conformal scaling limit or of an open neighborhood of stable
Hamiltonians. This qualitative argument has no rate. For the specific
unperturbed chain see the separate estimates on [open levels](strip.md),
[bulk velocity](speed.md) and [charged sectors](tlj_sectors.md). The $k=3$ even category is Fibonacci. The results
here do not assume or establish a gap estimate in a specified periodic
hoop sector.
