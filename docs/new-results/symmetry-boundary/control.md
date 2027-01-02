# Same neutral spectrum, different charged thresholds

Consider a finite Abelian group $G$ written additively. A site has a
register of grade $a\in G$ and a qubit of grade zero. Keep precisely
the observables preserving total grade on each interval. Thus
$\mathcal C=\mathrm{Vec}_G$ and $X=\bigoplus_a a^{\oplus2}$.
Throughout, label a central object by $(a,\chi)$ if the **field**
increases physical grade by $a$ and its line crosses grade $b$ by
the phase $\chi(b)$. With fields $I\to I Fz$ this means $Fz=-a$.

## An arbitrary massive register above a gapless vacuum

Choose $e(0)=0$, $e(a)>0$ for $a\ne0$, and
$e(a+b)\le e(a)+e(b)$. Give a register of grade $a$ energy $e(a)$.
On the neutral qubits take a positive XX chain with terms

$$
 h_j=n_j+n_{j+1}-
 e^{i\theta} b_j^* b_{j+1}-e^{-i\theta} b_{j+1}^* b_j,\qquad
 b=|0\rangle\langle1|,\quad n=b^*b,
$$

where $\theta/(2\pi)$ is irrational. Each term is
$(b_j-e^{i\theta}b_{j+1})^*(b_j-e^{i\theta}b_{j+1})$.
The vector with both registers zero is a product ground state.
On a ring the annihilators on a zero vector would satisfy
$b_j\Omega=e^{i\theta}b_{j+1}\Omega$ around the cycle, hence
all vanish. In infinite volume even the local ground condition
on the qubits forces this vacuum. Testing the energy form on $b_j$
and using $b^*[b^*,b]=-b^*$ gives
$2 f_j\le f_{j-1}+f_{j+1}$ for $f_j=\|b_j\Omega\|$ by
Cauchy–Schwarz. Bounded convex sequences on $\mathbb Z$ are
constant. If the constant is positive, equality forces
$b_j\Omega=e^{i\theta}b_{j+1}\Omega$ throughout. Then
$b_i b_j\Omega=0$ for all sites since $b_i^2=0$, which allows
at most one excitation in every interval, contradicting positive
constant density.

The one-particle dispersion is $2-2\cos(k+\theta)$. On the infinite
line the $n$-particle operator is the restriction of the sum of these
one-particle operators to the exterior power. This follows by ordering
the occupied sites. Nearest-neighbor hops cannot cross without a
collision and the diagonal cost is $2n$. Fourier transformation
therefore gives spectrum $[0,4n]$. Antisymmetry does not change the
closed range since one can use disjoint small momentum intervals
with distinct centers and take limits. There is no normalizable
zero vector with $n>0$. Taking all finite particle sectors gives
$[0,\infty)$ and one vacuum.

In the product representation the symmetric vacuum sector consists
of finite configurations of total grade zero, tensored with the
qubit space just described and completed. A local shift of a register
gives the other grade sectors. A half-line character string acts
diagonally by the character of the right grade, well-defined on
finite deviations and fixing the vacuum. This implements the twist
and commutes with the Hamiltonian. The [matrix-unit test](examples.md)
shows irreducibility and inequivalence of different total grades.
The Hamiltonian on an inserted field is precisely the total energy on
the target sector, since the source vector has energy zero. Thus

$$
                \operatorname{Spec} K_{a,\chi}=[e(a),\infty).
$$

Subadditivity bounds the cost of every grade-$a$ configuration
below by $e(a)$. One register realizes it, and the neutral continuum
fills the ray.

**Why this does not contradict the charge theorem.** The state
absorbs exactly the $(0,\chi)$, once each. They form the Lagrangian
algebra $A=\bigoplus_\chi (0,\chi)$. Double braiding with
$(0,\psi)$ on a line raising grade by $a$ is $\psi(-a)$.
All tests equal one only for $a=0$. The local right modules over
$A$ therefore give only the trivial residual order. The other
modules really are massive. The interval purity is one, so a purity
hypothesis by itself would miss this distinction completely.
Even tensoring this example with a chain of nontrivial residual order
leaves the massive registers outside the local module category.

## An intrinsic comparison on the very same sites

Take $G=\mathbb Z_2$. Relabel each site's four basis vectors as
two consecutive spins with the **total parity of the pair** equal
to the register grade. Use the uniform half-filled hopping chain on
these spins at zero field. Both bonds inside and between the pairs
are active. This is exactly the same net of symmetric interval
algebras, with the same collection of four bulk labels. Use the
pure state of [the filled interval calculation](examples.md).
There the half-chain sign test and the odd Majorana show that
$A=\mathbf1$. All four charges are residual.

Even the simpler [purity argument](purity.md) works here. A two-point sum suffices.
On an interval of $l$ spins the local even density is the gauge
invariant quasifree density, already block diagonal in parity.
If $t_i$ are eigenvalues of the compressed Fermi projection $P_l$,
diagonalizing the modes gives independent occupations, by Wick's
rule. Thus

$$
 \begin{aligned}
  -\log\operatorname{Tr}\rho_l^2
   &= -\sum_i\log(1-2t_i(1-t_i))
     \le 4\operatorname{Tr}(P_l-P_l^2)\\
   &=4\sum_{i\in I,j\notin I}|P_{ij}|^2=O(\log(1+l)).
 \end{aligned}
$$

The last bound sums $\min(l,d)/d^2$ over distances $d$.
Hence **all four thresholds are zero** by [the two-copy theorem](residual.md).
For hopping, the neutral particle-hole spectrum fills the positive
half-line by adding independent pairs with disjoint wave packets.
All four spectral sets therefore do so. In particular, for $e(1)=1$
the two examples have identical neutral energy sets, with odd
thresholds one and zero respectively.

The inference from the state in the second example works for any
periodic finite-range interaction for which that same state is a
ground state. It needs no formula for charged eigenvectors and
makes no assertion that the state is unchanged by perturbations.
