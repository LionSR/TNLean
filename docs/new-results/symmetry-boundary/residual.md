# Which charges have to be cheap?

A gapless magnet may cost a fixed energy to flip one spin. Thus
knowing that cheap excitations exist does not by itself tell us
**which charges** they carry. For a fusion chain, first remove the
charges that the state can absorb. Then distinguish charges that
can still move through the enlarged system from lines with an
observable string on one side.

## The residual charge theorem

Take the [infinite-chain assumptions](infinite.md). In particular
the symmetric chain $B$ has a site generating a finite unitary
fusion category $\mathcal C$ after blocking. Take a pure periodic
ground state of a bounded periodic finite-range interaction in $B$.
Write $A$ for the full internal end of the state and
$$
                 \mathcal R=Z(\mathcal C)_A^0
$$
for the residual topological order. On each charged representation
fix the generator by [the same local commutator](charged.md).
An independent additive energy offset for each charge is excluded.

**Every simple two-sided local charge has zero threshold.**
$$
          \boxed{\quad
             \inf\operatorname{Spec} K_z=0
                      \quad(z\in\operatorname{Irr}\mathcal R).
          \quad}                                                 \tag{1}
$$
There is no entropy, finite bond, vacuum multiplicity or level
count hypothesis in (1). Zero need not be an eigenvalue.

* By [channel addition](momentum.md), each such joint energy and
  momentum support is the neutral one up to a rotation in momentum,
  even for noninvertible charges with multiple fusion channels.
* If $\mathcal R$ is nontrivial and the vacuum kernel finite,
  **all these energy spectra equal $[0,\infty)$**. Indeed a simple
  $z\ne\mathbf1$ and its dual can return to the unit. The
  [addition rule with the original vacuum removed](charged.md)
  puts zero in the spectrum on $\Omega^\perp$. By purity and
  periodicity a finite kernel contains only $\Omega$ up to scalars.
  Hence there are arbitrarily small positive neutral energies.
  Adding them and taking limits fills the ray. This gives a second
  proof of [the gap obstruction](infinite.md), independent of
  the spin embedding and the split property.
* One-sided solitons in $Z(\mathcal C)_A$ can remain massive.
  The [register and hopping chains](control.md) have the same local
  algebras and the same neutral spectral set. Their odd thresholds
  differ because the part of the bulk that is absorbed differs.

This is a paper result. The finite identities checked in the code
are listed [separately](checks.md).

## The experiment and the proof

Use the chain $D$ obtained by adjoining just the absorbed charges,
as justified below. Take two independent copies of the state. Leave
a long interval $I$ between buffers of width $r$. Call the whole
interval $J$.

$$
   \text{exterior}\quad|\quad L\quad|\quad I\quad|\quad R
                   \quad|\quad\text{exterior}.
$$

Swap interior multiplicities, inserting $z$ in one copy and its
dual in the other. Let a second operation on the outside close the
charge lines and maximize the resulting overlap. There are two
ways to bound this same number.

1. **Distance.** Suppose a charge costs at least $g>0$. The
   [propagation bound](buffer.md) makes every such overlap
   exponentially small in $r$, uniformly in the length of $I$.
   It allows **any** bounded exterior map intertwining $D(J)$
   on each copy. Only the charged threshold is needed.
2. **Information.** At fixed $r$, making $I$ long removes every
   nontrivial central line between the buffers. [The surviving
   state](collars.md) has just the right dimension weights to
   [transport its two ends through the charge fields](swap.md).
   Optimizing the exterior contraction gives a trace norm. The
   [two-ensemble estimate](readout.md) shows that exponential
   suppression of all channels would require mutual information
   of order $r$ between the interior and the buffers.
   But [entropy subadditivity](entropic.md) lets us choose
   arbitrarily long interiors with mutual information $o(r)$.

Use all isometries from orthonormal bases of maps $a\to b Fz$ as
in [the explicit construction](swap.md), and use all its output
coordinates $u$. These are the finite collection of channels in
the information estimate. Their norms and the norms of the
reversed coordinates are uniformly bounded. The two estimates
contradict each other, proving (1) by charged positivity.
An independent [spectral cutoff argument](affinity.md) works with
only one choice of isometry for each $a$.

**Why optimize the exterior?** A literal swap on the exterior
alone measures a buffer purity. That gives a [short proof](purity.md)
if few low levels are present. It would lose an exponential factor
if the buffer itself had extensive entropy. The optimized test
pays only for correlations. In the combination of entropies
$S(n)+2S(r)-S(n+2r)$, any common linear term cancels exactly.
No assertion about the open zero-entropy-density conjecture is
required.

## An elementary check

For a parity-invariant pure spin state split the spins into interior,
buffers and exterior. Use two copies and write $S_I,S_E$ for the swaps
on the interior and exterior, $U_I$ for parity on the first interior.
If $\rho$ is the state on the interior and buffers and $\rho_M$ its
buffer marginal, the two-copy trace identity gives

$$
 \left\langle\tfrac12(S_I-U_I S_I U_I^*) S_E\right\rangle
   =\tfrac12\left(\operatorname{Tr}\rho_M^2-
        \left\|\operatorname{Tr}_I(U_I\rho)\right\|_2^2\right).     \tag{2}
$$

The first operator in parentheses divided by two changes parity in
each copy. To verify (2), multiply the swaps by the full swap, which
fixes the two-copy vector. Only the buffer swap survives and the two
parities now act on different copies. This computation also works for
an infinite exterior in an irreducible spin representation by using
its Hilbert space factor complementary to the finite region.

For a single control spin in $I$ entangled as
$(|00\rangle+|11\rangle)/\sqrt2$ with a spin in the exterior, and
two other independent Bell pairs each joining one buffer spin to
the exterior, the answer is $1/8$. Indeed $\rho_M=1_4/4$ and the
parity trace vanishes. For the all-zero product state the answer
is zero. Vertex labels and their intertwiners replace parity signs
in the general experiment. This is a mathematical test on two
copies, with no assumption of experimental access to a virtual leg.

## Which chain to use

Apply the experiment to $D=|A|$, obtained by adjoining the absorbed
fields to $B$. The [extension argument](infinite.md) gives a pure
ground state $\eta$ of $D$ with the same Hilbert space and dynamics.
It is periodic for the ordinary translation of $D$ after taking a
power. Indeed translating and identifying the restriction to $B$
by its state shift gives an extension of the same irreducible
representation on the same space. There are finitely many of these,
as shown there, hence finitely many such translates of $\eta$.

By [Jones–Schatz–Williamson, §4](https://arxiv.org/abs/2410.08884),
$D$ is the chain of the indecomposable unitary multifusion category
$\mathcal E=\mathcal C_A$ and the free site object $X A$. Every
simple occurs by free-forgetful adjunction after blocking.
[Bunner–Jones, Theorem 2.14](https://arxiv.org/abs/2605.21327)
and [Evans–Jones, Theorem 3.15(3)](https://arxiv.org/abs/2507.05185)
identify its finite DHR charges, respectively, with
$Z(\mathcal E)$ and $\mathcal R$. By the fully faithful action on
$H$ after restriction to $B$, the representations from distinct
simples are irreducible and disjoint already on $B$. Thus only the
unit can be absorbed in $D$. This is why the experiment sees the
residual category.
