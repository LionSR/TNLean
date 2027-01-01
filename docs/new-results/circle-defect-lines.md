# A thermal test for circle defects

This is the line classification used in the [circle theorem](circle-defect-classification.md).
The main idea is to Fourier analyze an ordinary torus trace as we
vary a shift. It is a positive function, since we can exchange time
and space. That positivity prevents a simple line from hiding in a
set of charges of vanishing thermal weight.

**Why a second normalization?** Imagine a probability distribution
on a set of shifts whose Fourier coefficients are $c_x$. A trace
with coefficients $p_x\overline{c_x}$ then has average
$\sum_x p_x|c_x|^2$ in that distribution. If the trace goes to zero
for each shift and stays bounded, the average goes to zero. The
physical trick below is to get the distribution from the *same*
experiment by dividing out just the oscillator partition function.
A finite positive measure suffices. It can even be a point mass.

Use the [stated hypotheses](circle-defect-classification.md#the-experiment).
In particular use ordinary **unitary** topological defects. We do not
assume current conservation on the unknown line, nor exchange of
cycles with current sources turned on.

## The two tests from sewing

Let $H_R=L_0+\bar L_0$ omit the common vacuum shift, and put
$Z_R(t)=\operatorname{Tr}e^{-tH_R}$. For parallel interfaces
$X,Y:R\to S$ write

$$
 [Y,X]_t=\frac{\operatorname{Tr}(D_Y^\dagger D_X e^{-tH_R})}{Z_R(t)} .
$$

The tests we need are

$$
 [Y,X]_t\ge0,\qquad
 \lim_{t\downarrow0}[Y,X]_t=\dim\operatorname{Hom}(Y,X).
$$

For the first, exchange cycles. For the second, cancel the common
Casimir factor in the exchanged traces. At inverse temperature
$4\pi^2/t$ only the weight-zero terms survive. Convergence at one
positive inverse temperature suffices for dominated convergence.
We use these tests also with shifts inserted in $Y$. Nonnegativity
here is a *mixed* assertion. It does not follow just from positivity
of $D_X^\dagger D_X$.

A consequence worth noting is that equal operators imply isomorphic
lines. The squared distance of the two operators, in the limit of
this pairing, is the sum of the squares of the differences of
multiplicities of simple summands. In particular a nonzero overlap
between two simples in the limit identifies them.

## The comparison interfaces

For a charge $x=(m,w)$ put

$$
 u_\pm(x)=m/R\pm wR,\qquad
 h_\pm=u_\pm^2/4,\qquad Q_R(x)=m^2/R^2+w^2R^2.
$$

Choose the two signs of the transmitted currents. The real map
$M$ from source charges to target charges is given by
$u_\pm^S(Mx)=\epsilon_\pm u_\pm^R(x)$. Up to simultaneous negation
the possibilities are

| Signs | $Mx$ | Condition for a full-rank common lattice |
| --- | --- | --- |
| $(+,+)$ | $((S/R)m,(R/S)w)$ | $S/R$ rational |
| $(+,-)$ | $(SRw,m/(SR))$ | $SR$ rational |

When the condition fails there is no nonzero integral match of that
type. Otherwise $K_M=\{x\in\mathbb Z^2:Mx\in\mathbb Z^2\}$ has finite
index $d_M$. Use the usual comparison interface $Y_M$. It kills
charges outside $K_M$ and on $x\in K_M$ is $\sqrt{d_M}$ times the
unitary oscillator identification with the stated current signs.
On the charge ground vector include the phase $1$ for equal signs
and $(-1)^{mw}$ for opposite signs.

These are the operators of Fuchs, Gaberdiel, Runkel and Schweigert
(FGRS) [§4.1, (4.6)–(4.9)](https://arxiv.org/pdf/0705.3129#page=8)
in units with self-dual radius one. We use the ordinary finite
gauging realization. For example, if $S/R=p/q$ in lowest terms,
keep $q\mid m$ and $p\mid w$. Gauge the order-$q$ translations and
the order-$p$ dual translations. Their mixed anomaly restricts
trivially by coprimality. The two steps divide the radius by $q$
and multiply it by $p$. Composing with T-duality and inversion
gives the remaining cases. Existence in the sewing system is an
input. We only need finitely many signs and their translates by
ordinary shifts.

For $a=(a_1,a_2)\in T=(\mathbb R/\mathbb Z)^2$ the shift $T_a$
has charge phase $\chi_x(a)=\exp(2\pi i(ma_1+wa_2))$.
This orders the two chemical potentials by the charges they measure.
In the hyperbolic pairing convention the coordinates of a flux are
interchanged. By character orthogonality,

$$
 Y_M^\dagger Y_M\simeq\bigoplus_{a\in K_M^\perp} T_a,\qquad
 K_M^\perp=\{a:\chi_x(a)=1\text{ for every }x\in K_M\}.
$$

The equality holds on operators by the displayed action, and hence
on lines by sewing. Rigidity gives simplicity of $Y_M$ because the
identity occurs once.

## One generic primary tests common invariant fields

Assume $R$ irrational. Call $x$ regular if **both** $u_\pm(x)$
are nonintegers. For either sign, with $w$ fixed, at most one $m$
can be exceptional. Otherwise the difference of two integers divided
by $R$ would be a nonzero integer. This gives a bound without a
density assumption on the radius.

Write $P(t)=\prod_{j\ge1}(1-e^{-tj})^{-1}$ and
$\Theta(t)=\sum_x e^{-tQ_R(x)/2}$, so $Z_R=P^2\Theta$. With
$p_t(x)=e^{-tQ_R(x)/2}/\Theta(t)$ we have

$$
 \sum_{x\text{ exceptional}}p_t(x)
 \le \frac{2}{\sum_{m\in\mathbb Z}e^{-t m^2/(2R^2)}}
 \ \longrightarrow\ 0.
$$

The same estimate with momentum and winding exchanged holds.
The argument covers the quadratic irrational case of FGRS, in
which an entire rank-one family can be exceptional.

By FGRS [§4.2, (4.12)](https://arxiv.org/pdf/0705.3129#page=10)
each regular Fock pair is irreducible under the two Virasoro
algebras. A degenerate chiral Fock space with $u=s\in\mathbb Z$
decomposes into primaries of weights $(|s|+2k)^2/4$, $k\ge0$.
Thus a regular primary can occur on the other circle only by one
of the four exact charge matches above.

Let $\mathcal C$ be a finite category of internal lines on the
source and $d_i$ its simple dimensions. Its invariant projector is

$$
 P_{\mathcal C}=\frac{\sum_i d_i D_i}{\operatorname{Dim}\mathcal C},
 \qquad \operatorname{Dim}\mathcal C=\sum_i d_i^2 .
$$

Indeed multiplication by $D_j$ on the left acts on the numerator by
$d_j$ by Frobenius reciprocity and the dimension law. The operator
is self-adjoint and fixes every invariant vector. Its fraction of
the thermal trace is at least $1/\operatorname{Dim}\mathcal C$,
by keeping just the identity contribution and applying the first
sewing test. In particular a regular primary must occur in the
invariant sector. A finite test temperature suffices whenever the
exceptional bound is below that fraction.

Suppose two invariant sectors have the same joint Virasoro spectrum.
If one radius is irrational, use it as source. A regular primary
forces $S/R$ or $SR$ to be rational. If both radii are rational this
is automatic. Equality of the two-variable state counts already
implies equality of primary multiplicities, by subtracting irreducible
characters in order of increasing total weight. Unitarity and finite
multiplicities below every bound justify this subtraction.

Conversely, when a rational relation holds take the annihilators
of $K_M$ and $M K_M$ on the two sides. Their invariant fields match
including products by the [vertex calculation](finite-shift-defects.md#local-operators).
This proves the comparison even allowing noninvertible lines on
both sides. Equivalently one can ask for a nonzero bounded sewn
interface. Its self-overlap has positive limit, whereas in the absence
of either match all its support would be exceptional. The reverse
implication uses $Y_M$.

## Classifying a simple line by positivity

Suppose again that $R$ is irrational. The claim is that every simple
$X:R\to S$ is a shift of one of the comparison interfaces.

On each regular charge $x$, Schur's lemma makes $D_X$ a sum of
scalar multiples of the oscillator identifications for the allowed
sign choices. Different choices have different target charges because
neither $u_\pm$ vanishes. Write the amplitudes as $\lambda_M(x)$,
using the same ground-state phases as $Y_M$. Set them to zero on
exceptional or unmatched charges. The self-overlap test gives

$$
 \lim_{t\downarrow0}\sum_M\sum_x p_t(x)|\lambda_M(x)|^2=1 .
$$

The omission of exceptional charges costs at most $\|D_X\|^2$ times
their thermal fraction. There is no assumption that $X$ acts by
scalars on the exceptional Fock spaces.

Fix $Y=Y_M$. The variable in the next experiment is a real shift $a$
on the source. Set

$$
 G_t(a)=[Y T_a,X]_t,\qquad F_t(a)=\Theta(t)G_t(a).
$$

Both functions are continuous and nonnegative by sewing. Also
$G_t\le B=\|D_Y\|\|D_X\|$. A Fourier coefficient of $F_t$ is the
trace on one Fock space divided by $P(t)^2$, so

$$
 \int_T \chi_x(a) F_t(a)\,da =
 e^{-tQ_R(x)/2} c_x,\qquad
 c_x=\sqrt{d_M}\,\lambda_M(x)\qquad (x\text{ regular}).
$$

Here $da$ is normalized Haar measure. The absolute value of *every*
coefficient is bounded by $B e^{-tQ_R(x)/2}$. In particular the
measures $F_t(a)\,da$ have mass at most $B$, by taking the zero
coefficient. Compactness gives a weak limit $\mu$ along a subsequence
$t\downarrow0$. On every regular charge $\int\chi_x\,d\mu=c_x$.

**The key identity.** Integrate the full normalized trace against
that one fixed measure. Absolute summability gives

$$
 \left|\int_T G_t(a)\,d\mu(a) -
  \sum_{x\ {\rm regular}}p_t(x)|c_x|^2\right|
 \le B^2\sum_{x\ {\rm exceptional}}p_t(x).
$$

Indeed the regular Fourier terms of $G_t$ are
$p_t(x)c_x\overline{\chi_x(a)}$. The remaining terms have the
displayed bound even after integration. The identity holds for every
$t$, regardless of which subsequence produced $\mu$.

If no translate of $Y$ were isomorphic to $X$, then $G_t(a)$ would
tend to zero at every fixed $a$ by the second sewing test. Dominated
convergence would force the mean square for this sign choice to tend
to zero. If this happened for all the signs it would contradict the
unit self-overlap. Therefore some translate is isomorphic to $X$.

This argument explains why knowing all torus traces without their
physical interpretation would be insufficient. It uses positivity in
the exchanged channel and a rule identifying a zero-weight state
with a junction. Pointwise convergence of the traces alone would
allow peaks to move.

## The enhanced point

At $R=S=1$ use the same proof with a compact group in place of $T$.
For clarity, the following gives the details of this version, including
the normalization. The self-dual group is
$G=(SU(2)\times SU(2))/\{\pm(1,1)\}$. As a $G$ and Virasoro
representation the space is

$$
 \bigoplus_{j,k\ge0,\ j\equiv k\bmod 2}
  (V_j\otimes V_k)\otimes
  \mathcal V_{j^2/4}\otimes\overline{\mathcal V}_{k^2/4}.
$$

Here $j,k$ are integers, $\dim V_j=j+1$, and $\mathcal V$ denotes an
irreducible Virasoro module at $c=1$. This is FGRS
[(4.16)](https://arxiv.org/pdf/0705.3129#page=11), with twice their
spin labels. Each multiplicity space is a different irreducible $G$
representation $\rho$. Each chiral character with the Casimir
factor removed is
$\chi_j(t)=P(t)(e^{-tj^2/4}-e^{-t(j+2)^2/4})$ by (4.12). In
particular $\chi_j/\chi_0\to j+1$.

Write $X_\rho$ for the matrix of $D_X$ on the multiplicity space.
With $U_g$ the symmetry line, set $G_t(g)=[U_g,X]_t$ and
$F_t(g)=Z_1(t)G_t(g)/\chi_0(t)^2$. Thus

$$
 F_t(g)=\sum_{\rho=(j,k)}
 \frac{\chi_j(t)\chi_k(t)}{\chi_0(t)^2}
 \operatorname{Tr}(\rho(g)^\dagger X_\rho).
$$

The integral of this positive function selects just the vacuum
coefficient. For a weak limit $\mu$ of $F_t(g)\,dg$, Schur
orthogonality gives $\int\rho(g)\,d\mu(g)=X_\rho$. The factor
$1/\dim\rho$ cancels the character ratio. Integration of the
normalized trace now gives an *exact* identity

$$
 \int G_t(g)\,d\mu(g)=[X,X]_t .
$$

The trace series converge absolutely and uniformly at each $t>0$
by boundedness of $D_X$. The right side tends to one for a simple
$X$. Dominated convergence again forces some $U_g\simeq X$.
In particular, all simple lines at the enhanced point are invertible.
This recovers the unitary self-dual conclusion of FGRS §6.3 under
the stated sewing tests.

## How this matches the Lean estimate

The [analytic lemma](../../TNLean/Algebra/ChargeThermal.lean)
uses the conjugate of the regular part of the trace.
For an irrational source insert the following data in
[the error estimate](../../TNLean/Algebra/ChargeCircle.lean).

* Use the allowed sign choices as the finite index set, shifts as
  the compact parameter space and all charge pairs as the countable
  index. Set $c_x=0$ on exceptional charges.
* Give the $M$-th comparison weight $p_t(x)/d_M$. This divides
  the regular part of the mixed trace by $d_M$ and its mean square
  becomes $\sum_x p_t(x)|\lambda_M(x)|^2$.
* A single constant times $p_t(x)$ on exceptional charges bounds
  the discarded parts of the self-overlap and of all mixed traces.
  Use the winding marginal times the maximum momentum probability
  times that constant as the row bound. Its sum tends to zero.
* The skipped charge contributions to a mixed trace need not be
  positive. The bound above applies to their absolute values.
  Use a sequence such as $t=1/(k+1)$.

At the enhanced point take the single family of all $U_g$. The
indices are the matrix entries of $\rho$, the coefficients are the
corresponding entries of $X_\rho$, and the weight of each entry
is $\chi_j\chi_k/Z_1$. Absolute summability of the entrywise bounds
at each positive temperature follows from the Gaussian factors,
which dominate the polynomial growth of the matrix sizes.

## Scope relative to prior work

FGRS distinguish a defect from its action on the bulk state space.
Their [§4.5, Q3](https://arxiv.org/pdf/0705.3129#page=14)
imposes a unique, isolated weight-zero state in the self-overlap.
They give the current-preserving list in §6.2, treat the self-dual
point in §6.3 and discuss the remaining possibilities after (4.15)
and at the end of §6.3. We use positivity and vacuum sewing also for
**mixed** overlaps with standard probes, and a bounded operator for
the unknown line. This is an answer under those hypotheses, without
asserting that the self-overlap condition alone implies them.

The usual examples of geometric shifts, duality lines and enhancement
are established physics. The test here is the positive measure
argument that forces one of the listed lines to occur. For interfaces
with a noncompact mode see Argurio, Galati and Godechal
[§§1, 5 and the discussion](https://arxiv.org/pdf/2604.09126).
A continuous spatial spectrum lacking a normalizable vacuum does
not give the required self-overlap.
