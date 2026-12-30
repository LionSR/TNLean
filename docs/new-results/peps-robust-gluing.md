# Which PEPS separators glue robustly?

Fix one finite middle tensor. Allow **both** exteriors to vary freely,
including their physical dimensions, external bond dimensions and ranks.
When does the angle between the two pair spaces stay uniformly away from
the obstruction to gluing?

The answer is a finite linear system on the middle tensor alone. It
depends only on its kernel. In particular a uniform strict bound exists
exactly when **one invertible physical filter makes every pair glue
orthogonally**. We obtain a converse at strict error to the
[one-boundary criterion](peps-one-boundary.md), and a matrix algebra
criterion that separates robust gluing from exact intersection.

## Statement

Work over finite-dimensional complex Hilbert spaces. Let
$M:L\otimes E\otimes R\to H$ be the open map of the separator.
$L$ and $R$ collect the two interfaces, $E$ all other exposed bonds.
There is no assumption of injectivity, translational invariance or any
particular geometry inside a region. For a PEPS partition with no direct
left-to-right bond these are the usual three open maps grouped along
the cut.

Write $A\subseteq F_L\otimes L$ and $Z\subseteq R\otimes F_R$ for
the spans of the exterior tensors over their external indices. Apply
$I\otimes M\otimes I$ to the following subspaces to obtain $U,V_r,W$.

| Physical space | Virtual input |
| --- | --- |
| $U$ | $A\otimes E\otimes R\otimes F_R$ |
| $V_r$ | $F_L\otimes L\otimes E\otimes Z$ |
| $W$ | $A\otimes E\otimes Z$ |

The defect is $\delta(A,Z)=\|P_U P_{V_r}-P_W\|$, with orthogonal
projections. It lies in $[0,1]$ and equals one exactly when
$W\subsetneq U\cap V_r$. Call $M$ **robust** when
$\sup_{A,Z}\delta(A,Z)<1$ over all finite sizes. This is stronger
than exact intersection for every exterior pair.

Remove the invisible rows by
$$
 \pi:E\otimes R\twoheadrightarrow V,\qquad
 w\longmapsto (M(e_i\otimes w))_{i=1}^{\dim L}
$$
with codomain its range. Put $M=m(I_L\otimes\pi)$ and $K=\ker m$.
On $V$ form two unital algebras
$$
 C=\{c:c\pi=\pi(a\otimes I_R)\text{ for some }a\in\operatorname{End}E\},
 \qquad B=\{b:(I_L\otimes b)K\subseteq K\}.
$$

**Theorem.** The following are equivalent.

1. $M$ is robust.
2. There is an elementary map
   $Q(X)=\sum_i c_i X d_i$ with $c_i,d_i\in C$, $Q(I)=I$ and
   $Q(\operatorname{End}V)\subseteq B$.
3. There exists a unital semisimple $S\subseteq C$ with $S'\subseteq B$.
   Here $S'$ denotes its commutant in $\operatorname{End}V$.
   One can additionally require $C=S\oplus J(C)$ as vector spaces,
   where $J(C)$ is the Jacobson radical.
4. There exists an invertible $f:H\to H$ such that $fM$ has zero
   defect for every pair. It suffices to make the two identity
   attachments exact, one maximally entangled vector on each interface.
5. Some relative error $\varepsilon<1$ satisfies the
   [one-boundary factorization condition](peps-one-boundary.md)
   for $M$, including its support condition.
6. After deleting any rectangle of physical exterior coordinates,
   the projected pair spaces intersect exactly in the projected
   joint space for every exterior pair. Two specified joint vector
   memberships after such deletions suffice.
7. The stack $M\otimes S$ has exact intersection for every exterior
   pair, where $S$ is the fixed triangular tensor defined below.
8. The stack $M\otimes N$ has exact intersection for every exterior
   pair whenever $N$ does. The exteriors can couple the layers.
9. Two copies $M\otimes M$ have exact intersection for every coupled
   exterior pair. [Three specified pairs suffice](#three-tests-on-the-square).

Existence of a uniform bound in item 1 can already be tested at
$\dim F_R=g=\dim V+(\dim E)(\dim R)$ and at most $g\dim R$ right
external labels. For each such right tensor take $Y_0=E\otimes Z$,
$Y=(\pi\otimes I_{F_R})Y_0$, $y=\dim Y$, $q=g\dim V-y$.
It suffices to take $q$ left
external labels and
$\min\{q\dim L,\lfloor\sqrt{2yq+1}\rfloor\}$ left physical labels.
The entries still vary continuously. The theorem concerns existence
of a strict bound. It does not identify the optimal two-sided defect
with the optimal error at those sizes.

The sizes use the *image* of the right constraint. Both $y$ and $q$
are at most their values before compression, since the constraint
and quotient both map onto their effective versions. For example,
take $\dim E=\dim R=2$, let the invisible rows be $e_2\otimes R$,
and set $\dim Z=6$ at $g=6$. With $\dim L\ge2$ the sufficient left
sizes decrease from 12 external and 17 physical to 6 and 8.

Item 2 has only finitely many scalar linear equations.
Choose a basis $c_1,\ldots,c_s$ of $C$. Solve in $s^2$ coefficients
for $Q(X)=\sum_{i,j}\lambda_{ij}c_i X c_j$. Test $Q(I)=I$ and apply
annihilators of $B$ to $Q$ of each matrix unit. With $v=\dim V$
this takes at most $v^2(1+v^2-\dim B)$ scalar equations.
There are no positivity or rank constraints.

## From exterior angles to the linear test

For fixed $Z$ the [optimal one-sided theorem](peps-exact-gluing.md)
gives a common correction for all $A$. In effective coordinates,
put $Y=(\pi\otimes I_{F_R})Y_0$. A bound $\delta\le\varepsilon<1$
for every $A$ is equivalent to a projection $D$ with kernel $Y$ such
that, with spectators implicit,
$$
  (1-\varepsilon^2)\|m D x\|^2\le\|mx\|^2. \tag{1}
$$
Here $D$ acts identically in each $L$ row. To see that compression is
lossless, write $p=\pi\otimes I_{F_R}$. Choose a section $s$ of $p$
lifting $Y$ into $Y_0$. A projection $J$ onto $Y_0$ gives
$D=p(I-J)s$. Conversely, for any projection $J_0$ onto $Y_0$ use
$J=J_0+s(I-D)p(I-J_0)$. This fixes $Y_0$ and $p(I-J)=Dp$.

One can also compress *before* applying the small-stack argument.
Write $P=m\otimes I_{F_R}$, $W=V\otimes F_R$, $\rho:W\to W/Y$,
and take any section $u$ of $\rho$. For a stack $x_i\in L\otimes W$
use the coordinates of $\rho x_i$ as the left tensor. The lift
$su\rho x_i$ is admissible. A successful angle test gives joint
lifts $G\rho x_i$ with a common $G:W/Y\to Y_0$. Set $D=(u-pG)\rho$.
It has kernel $Y$ and $I-D$ maps into $Y$. As
$u\rho x_i-(x_i-y_i)$ lifts into $L\otimes Y_0$ for every
$y_i\in L\otimes Y$, the projection inequality gives
$$
 (1-\varepsilon^2)\sum_i\|PDx_i\|^2
 \le\sum_i\|P(x_i-y_i)\|^2.
$$
This $D$ can depend on the stack. Applying the minimax and rank
reduction argument to stacks of coordinates in $W/Y$ produces one
$D$ satisfying (1) for all inputs with the smaller test sizes.

Each spectator block of $D$ belongs to $B$, by testing (1) on $K$.
Summing the single-row tests in (1) gives
$\|D\|\le (1-\varepsilon^2)^{-1/2}$, by the definition of the row norm.
Conversely, if such projections have norm at most $h$ uniformly, use
least-norm representatives modulo $K$. The induced norm in (1)
is at most $\kappa(m)h$, where $\kappa$ uses the nonzero singular
values. The zero map is automatically exact.

An average $Q$ gives the projections directly. Every $Y$ is invariant
under $C$ acting identically on each column. Apply $Q$ blockwise to
the orthogonal projection onto $Y^\perp$. It annihilates $Y$ and acts
as identity modulo $Y$. Moreover
$$
 h\le \|[c_1\ \cdots\ c_n]\|\,
        \|[d_1\ \cdots\ d_n]^{\mathsf T}\|,
$$
where the transpose stacks blocks vertically. This proves sufficiency
independently of the spectator sizes.

### Why an average is necessary

Write $N=\ker\pi$, fix a section $\sigma$ of $\pi$ and put
$X_a=\pi(a\otimes I_R)$, $r(a)=X_a\sigma$, $g(a)=X_a|_N$. Then
$r(\ker g)=C$. Use the **bilinear** trace pairing and let $C^\circ$
be its annihilator. At each real $t>0$ use the subspace
$$
 G_t=\{(t r(a),r(a)+d,t^{-1}g(a)):a\in\operatorname{End}E,\ d\in C^\circ\}
 \subseteq \operatorname{End}V\oplus\operatorname{End}V\oplus
                 \operatorname{Hom}(N,V). \tag{2}
$$

These are actual effective right spaces. To construct them take
$F_R=(V\oplus V\oplus N)^*$. In $\operatorname{Hom}(F_R^*,E\otimes R)$
generate the space invariant under changes of $E$ from the single map
$(t\sigma,\sigma,t^{-1}\iota_N)$, and add in the middle slot all
$z:V\to E\otimes R$ satisfying $\operatorname{tr}(X_a z)=0$ for
every $a$. This last space is already invariant and maps onto $C^\circ$.
Indeed for $d\in C^\circ$, the functional
$a\mapsto\operatorname{tr}(r(a)d)$ factors through $g$, hence equals
$\operatorname{tr}(g(a)b)$ for some $b:V\to N$ by trace duality.
Take $z=\sigma d-\iota_N b$. Every invariant space upstairs is of
the form $E\otimes Z$, by applying matrix units on $E$. This proves
(2) and the right size bound.

If $M$ is robust, choose uniformly bounded projections $P_t=I-D_t$
onto $G_t$ with entries in $B$. Set $T_t=t^{-1}(P_t)_{12}$.
This map kills $C^\circ$. For $d\in C^\circ$ the same factorization
through $g$ gives $\operatorname{tr}(d T_t X)\to0$ by the third
component of $tP_t(0,X,0)$. Since $P_t$ fixes $(t c,c,0)$ for
$c\in C$, we have $T_t c-c=-(P_t)_{11}c$, which differs from
$-t(P_t)_{21}c$ by an element of $C^\circ$. The latter block tends
to zero.

The maps $T_t$ themselves may diverge. Only the prescribed linear
moments have to converge. Their image is a finite-dimensional linear
space, hence closed. Thus there is a map $T$ with column blocks in
$B$, range contained in $C$, killing $C^\circ$, and fixing $C$ modulo
$C^\circ$. Replace $T$ by $T^2$ to make it idempotent. By trace
duality write $T(X)=\sum_i c_i\operatorname{tr}(d_i X)$ with both
factors in $C$. Its column blocks $v\mapsto T(v\phi)w$ are
$Q(w\phi)$, so $Q$ takes values in $B$.

To normalize, put $F=Q(I)\in C\cap B$. For $e\in C$ idempotent,
$T L_e T$ is idempotent where $L_e$ is left multiplication. Its trace
is $\operatorname{tr}(eF)$. If this is zero then $T L_e T=0$,
so $T(e)=0$ and $e\in C^\circ$, forcing $e=0$. A singular $F$
would have a nonzero spectral idempotent at zero, polynomial in $F$,
contradicting this test. Thus $F^{-1}\in C\cap B$ and replacing $d_i$
by $d_iF^{-1}$ gives a unital average.

## Robustness from two rectangular deletions

In fact the uniform strict bound in item 1 is equivalent to two
membership tests on explicit finite tensors. The tests use only
linear maps and subspaces. They also produce a single pair of
exteriors whose diagonal rescalings detect robustness.

### Measuring a failed intersection by a physical cutoff

This estimate applies to **any** pair of exteriors. Give their
physical labels nonnegative integer degrees $p_i,q_j$. Let $\Pi$
keep the coordinates with $p_i+q_j\le h$, and let $D_s$ multiply
by $s^{p_i+q_j}$. For $x\in U$ and $y\in V_r$ with $\Pi x=\Pi y$,
the defect after scaling the two physical legs satisfies
$$
 (1-\delta_s^2)\operatorname{dist}(\Pi x,\Pi W)^2
 \le |s|^2\|x-y\|^2,\qquad 0<|s|\le1.
$$
Indeed the scaled one-sided spaces contain $D_s x,D_s y$, and the
joint space is $D_s W$. Some $z\in W$ therefore satisfies
$(1-\delta_s^2)\|D_s(x-z)\|^2\le\|D_s(x-y)\|^2$.
Keep only the degrees through $h$ on the left and use the vanishing
of those degrees on the right. Cancel $|s|^{2h}$.

In particular robustness forces $\Pi U\cap\Pi V_r=\Pi W$ for every
such cutoff. The same conclusion holds for a fixed pair if the ratio
$|s|^2/(1-\delta_s^2)$ tends to zero along a sequence. A positive
distance gives a computable constant in a quadratic failure estimate.

### A single right flag

Fix a right tensor and degrees $q_j\in\{0,1\}$. Let $S\subseteq W$
consist of the columns with $q_j=1$, in the effective right ambient
space $W=V\otimes F_R$. The cutoff $p_i+q_j\le1$ removes only the
rectangle on which both degrees are one. It is a joint physical
projection. It need not factor into separate projections.

For a linear input map $g:X\to W$, set $Z=g^{-1}Y$. A single
membership test after this cutoff can force a linear map $T:X\to Y$
satisfying
$$
  T|_Z=g|_Z,\quad (g-T)x\in S\text{ if }gx\in Y+S,\quad
  \ker(Pg)\subseteq\ker(PT),
$$
where $P=m\otimes I_{F_R}$, suppressing identities on $L$.
For $g=I_W$ these conditions are equivalent to the projected
intersection for **every** left tensor and every binary $p$.
Indeed, the difference of two matching lifts, restricted to the
retained columns and padded by zeros, lies in $\ker P$. The discarded
columns lie in $S$ for a row retaining at least one coordinate. The
projection $T$ preserves both constraints, giving a joint lift.

To construct the test let $\rho:X\to X/Z$ and let $s$ denote $g$
after a section. For $d=0,1$ take the subspace $U_d$ of tuples
$u\in L\otimes(X/Z)$ for which $Psu$ matches some $Py$,
$y\in L\otimes Y$, on columns $d+q_j\le1$. Give a basis of $U_0$
degree zero and complete it inside $U_1$ with degree-one vectors.
Use their quotient coordinates as the left tensor. This takes
$n=\dim(X/Z)$ external and at most $n\dim L$ physical labels.
The lifted tuple and the comparators $y$ produce a common projected
vector. If it has a joint lift, one map $G:X/Z\to Y$ matches on the
retained columns of every chosen vector, hence on $U_0,U_1$ by
linearity. Set $T=g-(s-G)\rho$. The degree-zero tests give kernel
preservation. The degree-one tests on single rows with $gx\in Y+S$
give the condition on $S$ by normalization.

### The two graph tests

Let $Y=G_1$ in (2) and obtain a second space $Y'$ by replacing the
first slot of $Y$ by zero. This means setting the corresponding
physical entries in the right tensor to zero. Put $D=C+C^\circ$.
The useful slices are
$$
 \begin{aligned}
 (x,y,0)\in Y &\iff x\in C,\ y-x\in C^\circ,\\
 (0,y,0)\in Y' &\iff y\in D .
 \end{aligned}
$$
Use $X=\operatorname{End}V$ and $g(X_0)=(0,X_0,0)$ in the preceding
construction. Select the first slot as the high columns of $Y$, and
the second slot for $Y'$. Then $g^{-1}Y=C^\circ$ and $g^{-1}Y'=D$.
The respective left dimensions follow by trace duality.

| Test | Left external labels | Left physical labels, at most |
| --- | ---: | ---: |
| First | $d=\dim C$ | $d\dim L$ |
| Second | $j=\dim(C\cap C^\circ)$ | $j\dim L$ |

Both use $\dim F_R=\dim V+(\dim E)(\dim R)$ right physical labels
and at most $(\dim F_R)(\dim R)$ right external labels. The second
test is vacuous for nondegenerate trace on $C$.

Suppose both common projected vectors have joint lifts. Denote the
first component of the resulting map into $Y$ by $T$. It kills
$C^\circ$. For $a\in C$ use $(a,a,0)\in Y$ and the condition on the
high columns to see that the lift has form $(T(a),a,0)$. Thus
$T(a)\in C$ and $T(a)-a\in C^\circ$. The lift into $Y'$ has form
$(0,R(X_0),0)$ for every $X_0$, because $g(X_0)$ is supported on
its high columns. Hence $R$ maps onto $D$ and fixes $D$.

Both maps have column blocks in $B$. For $v\in\ker m$ and a
functional $\phi$ on $V$, apply kernel preservation to the tuple
of rank-one maps $v_\ell\phi$. Evaluate the output slot at any
$w\in V$. Consequently $TR$ also has blocks in $B$, maps into $C$,
kills $C^\circ$ and fixes $C$ modulo $C^\circ$. The trace
normalization above gives the required average directly. The
converse follows from the physical cutoff estimate.

### One diagonal orbit

Keep the first pair if its membership fails and the second otherwise.
Scale the selected physical labels by $s$ on both sides. Either the
tensor is robust, or the selected pair has a common projected vector
with $\operatorname{dist}(\Pi x,\Pi W)>0$. In the latter case
$$
 1-\delta_s^2\le
 |s|^2\frac{\|x-y\|^2}{\operatorname{dist}(\Pi x,\Pi W)^2},
 \qquad 0<|s|\le 1.
$$
Thus a strict bound on this orbit along **any** sequence of nonzero
$s\to0$ detects robustness. The constant depends on the pair. Compared
with using all rows of the scaled graph (2), this reduces the degrees
from at most four on the left and two on the right to one on each
side. The left physical bound falls from $(\dim F_R)(\dim V)(\dim L)$
to at most $(\dim C)(\dim L)$.

## Exact intersection under stacking

Stacking means taking the tensor product of the two separator maps,
pairing their left, exposed and right legs. The exterior tensors can
mix the layers in any way. With this quantifier, robustness is exactly
the property of preserving universal exact intersection under stacking.

**A fixed obstruction.** On two binary input legs and a trivial exposed
leg, let $S$ send $00,01,10$ to three distinct basis vectors and
$11$ to zero. Its kernel is a single product line, so it has universal
exact intersection by the [nest criterion](peps-exact-gluing.md).
To implement a rectangular deletion, copy the selected row and column
bits into the auxiliary virtual legs of the two exterior tensors.
A pair of matching projected vectors gives a matching pair for the
stack, by copying the bits even on the free sides. Any joint lift on
the stack restricts at the chosen bits to a joint lift on the original
retained coordinates. Thus exact intersection for $M\otimes S$ implies
item 6. In particular every nonrobust $M$ fails exact intersection
after adding the **same** universally gluing layer $S$.

**Arbitrary partners.** Write $N:I\otimes F\otimes J\to H_N$ and
assume it has exact intersection for all exterior pairs. Fix any
coupled right constraint $Z\subseteq R\otimes J\otimes F_R$.
Compress just the first tensor. The effective constraint
$$
 Y=(\pi\otimes\operatorname{id})(E\otimes F\otimes Z)
   \subseteq V\otimes F\otimes J\otimes F_R
$$
is invariant under $C$ acting on $V$, and also under all changes of
$F$. By matrix units on $F$ it is a right constraint for $N$ with
physical spectator $V\otimes F_R$. By the
[one-sided intersection criterion](peps-exact-gluing.md) there is a
projection $P$ onto $Y$ preserving the amplified kernel of $N$.

Use an average from item 2 on the first layer and put
$$
 T=\sum_i(c_i\otimes I)P(d_i\otimes I).
$$
It still projects onto $Y$ because $Y$ is invariant and
$\sum_i c_i d_i=I$. It still preserves the amplified kernel of $N$
because the factors act on its spectator. Moreover every block of
$T$ on $V$ belongs to $B$, so $T$ preserves the amplified kernel of
$m$ as well. The sum of these two kernels is exactly the product
kernel. To see the reverse inclusion, project the $L\otimes V$ tuples
of a product-kernel element onto $\ker m$. Applying $N$ commutes with
this projection and already gives tuples in $\ker m$. The difference
therefore vanishes under $N$. Lift $T$ through the row quotient,
using a section adapted to the right constraint. The one-sided
criterion now gives exact intersection for every coupled left tensor.

The conclusion for a merely exact partner is qualitative. For instance,
stacking the scalar identity with $S$ gives $S$ again, which has exact
intersection but no uniform strict bound. If the two exteriors were
required to factor between layers, exact intersection on the stack
would instead follow immediately from the two factor intersections.

## A linear test on just one right attachment

Use the **uncompressed** row space $W=E\otimes R\otimes F_R$,
right constraint $Y=E\otimes Z$, and let $F$ retain a subset of the
physical columns, setting all other columns to zero. Call $T$ admissible
when it maps $W$ into $Y$ and its row action preserves the kernel of
$M\otimes I_{F_R}$. Write $M_j(x)$ for physical output on column $j$,
for a tuple $x$ of rows. A section on $F$ is an admissible $T$ with
$$
 M_j(TFx)=M_j(x),\qquad x\in L\otimes Y,\quad j\text{ retained}.
$$
Only physical equality is required. All conditions are linear in $T$.

**Three nested sets suffice.** On the graph attachment (2) at $t=1$,
keep first all columns, then slots two and three, then just slot three.
Robustness is equivalent to existence of a section for each of these
three selections. It implies existence for every selection on every
right attachment, by lifting the effective flag splitting above.

Indeed suppose $U$ is a section on all columns and $T$ on $F$.
Use $P=U-TFU+TF$ on a left lift. It maps into $Y$ and preserves
the full kernel. On $Y$ it fixes all physical outputs since $U$
does and $TF$ preserves the kernel. Moreover on the selected
columns its output always equals that of $TF$, by cancellation.
It therefore corrects any pair agreeing on the retained entries of
a binary deletion. On the cut constraint $FY$, a section for $G$ is
$FT'$ whenever $T'$ is a section on $FG$ for $Y$. This proves
sufficiency by the two graph tests.

If no section exists there are constrained tuples $x_t$, selected
columns $j_t$ and physical linear functionals $\phi_t$ with
$$
 \sum_t \phi_t M_{j_t}(x_t)=1,\qquad
 \sum_t \phi_t M_{j_t}(TFx_t)=0
$$
for every admissible $T$. Indeed separate the identity outputs from
the image of the admissible maps on a basis of $L\otimes Y$ and
the selected columns. The count is at most the dimension of that
input space times the number of selected columns.

## Two different layers and the tensor square

Write $\mathcal I(M)$ for exact intersection for every finite exterior
pair and $\mathcal R(M)$ for robustness. For **nonzero** separators,
$$
 \mathcal I(M\otimes N)
 \iff \mathcal I(M)\ \land\ \mathcal I(N)\
       \land\ \big(\mathcal R(M)\lor\mathcal R(N)\big).
$$
A zero factor makes the joint tensor zero and can hide arbitrary
failure in the other factor. For the square, including the zero case,
$$
 \mathcal I(M\otimes M)\iff\mathcal R(M).
$$
In particular, one can replace the auxiliary triangular tensor in
item 7 by another copy of the tensor under study. These equivalences
concern the existence of a strict bound. They do not specify its value.

### Combining failures by one rectangular deletion

Take failed section tests on the two factors. Denote the right
constraints by $Y,Z$ and the two physical selections by $F,G$.
Pair the external labels and keep a physical label $(u,v)$ exactly
when $u$ is selected by $F$ **or** $v$ is selected by $G$. Thus the
coupled right tensor is obtained from the product by setting one
rectangle to zero. It uses $g_M g_N$ physical labels for input
sizes $g_M,g_N$.

Suppose the coupled right constraint has a row projection $P$
preserving the product kernel. For $x\in Y$, $y\in Z$ the map $P$
fixes
$$
 Fx\otimes y+(I-F)x\otimes Gy.
$$
The first term accounts for all columns selected on the first side.
The second term accounts for the remaining retained coordinates.
At a selected $v$, the slice of any output of $P$ belongs to $Y$
after contracting the second layer. At a selected $u$ the corresponding
slice belongs to $Z$.

Now let $x,y$ be tuples of constrained rows, one for each left label
of their respective layers. Let $a=\phi M_u$ and $b=\psi N_v$ read
out physical coordinates at selected $u,v$. Apply $P$ row by row.
The two slice operators
$$
 T(w)=(I\otimes b)P(w\otimes y),\qquad
 S(z)=(a\otimes I)P((I-F)x\otimes z)
$$
are admissible. For example a tuple in the kernel of the first layer,
paired with $y$, is in the product kernel. So is its image under $P$.
Contracting with the **physical** readout $b$ gives a tuple in the
first kernel. This argument allows invisible virtual rows in either
layer. Evaluation of the fixed vector gives
$$
 a(TFx)+b(SGy)=a(x)b(y).
$$
Sum over the separating inputs and readouts $(x_t,a_t)$ for the
first failed section. The same $T$ occurs in every term, so the first
sum vanishes. The right side sums to $b(y)$. Consequently $\sum_t S_t$
is a section for the second layer, a contradiction. By the
[one-sided kernel probe](peps-exact-gluing.md), the coupled right
tensor together with its specified left probe **fails exact
intersection**.

This proves that some layer must be robust. To recover universal
intersection for the first factor, use a free right constraint on the
second factor with all columns retained. Contract the product
projection against a second-layer input and readout paired to one.
The resulting admissible operator fixes $Y$ pointwise. This is where
nonvanishing of the second tensor enters. Swap the layers to obtain
the other assertion. Sufficiency follows from item 8.

### Three tests on the square

Pair the graph attachment with itself. For each of the three nested
sets above use the same selection on both copies, apply the rectangular
deletion and take the left kernel probe. If all three exact
intersections hold, none of the three section tests can fail. This
proves robustness. Conversely robustness gives universal intersection
on the square. No search over continuously varying exteriors is needed.

One copy is insufficient. The triangular tensor $S$ has universal
intersection. Its square kills the two matched pairs of interface
words $01,01$ and $10,10$ and retains both crossed pairs. Its kernel
fibres are incomparable. Concretely, impose the line spanned by
$|01\rangle+|10\rangle$ at each exterior. Each of the two crossed
output vectors can be obtained with either one-sided constraint.
Their joint image is only the line spanned by their sum.

## Why the sector algebra can be chosen compatibly

For a semisimple $S$, averaging onto $S'$ is standard. In matrix
units use $\sum_{\lambda,i,j}e^\lambda_{ij}X e^\lambda_{ji}/n_\lambda$
for blocks of size $n_\lambda$. The Lean proof instead projects onto
$S$ along $S^\circ$ and uses the preceding normalization. This works
since $J(S)=S\cap S^\circ$. For any matrix algebra this equality
follows from nilpotence of the radical and, in the converse direction,
the idempotent trace test for invertibility of $I-ax$ when
$x\in S\cap S^\circ$ and $a\in S$.

The simultaneous constraint $S'\subseteq B$ is the delicate direction.
Assume the linear test passed. The average fixes $C'$ pointwise. If
$J(C)=0$ take $S=C$. Otherwise, choose $0\ne x\in J(C)$ minimizing
$\dim Cx$. Then $xCx=0$. In fact $xax\ne0$ implies
$C(xax)=Cx$, hence $x=bxax$, impossible since $I-bxa$ is invertible.
Average a projection onto $\{v:xCv=0\}$. The resulting idempotent
$p\in B$ satisfies $px=x$, $xp=0$ and $pap=ap$ for all $a\in C$.

Put $q=I-p$ and $\Delta(a)=a-paq$. On the upper triangular algebra
of this splitting, $\Delta$ is multiplicative with square-zero kernel
$N_0$. Thus $D=\Delta(C)$ has smaller dimension. It admits an average
with factors $\Delta(c_i),\Delta(d_i)$, since this expands as
$$
 Q(X)-pQ(qX)-Q(Xp)q+pQ(qXp)q\in B.
$$
Inductively take $S\subseteq D$ semisimple with $D=S\oplus J(D)$
and $S'\subseteq B$. Write $\Omega(X)=\sum_j e_j X f_j$ for
an average onto $S'$ with $e_j,f_j\in S$.

Choose $Z:\operatorname{End}V\to C$ linear with
$\Delta Z(d)=d$ on $D$. Set
$$
 T(X)=\sum_i c_i Z(\Delta(d_i X)),\qquad
 U=\sum_j T(e_j)f_j .
$$
For $d\in D$, $\Delta T(d)=d$. Every column block of $T$ is $Q$
of a column block of $Z\Delta$, hence in $B$. Expanding in matrix
units gives $T(X)=\sum_k b_k X y_k$ with $b_k\in B$. Consequently
$U=\sum_k b_k\Omega(y_k)\in B$ and $Ud=\sum_j T(d e_j)f_j$ for
$d\in S$. Also $\Delta U=I$, so $U^{-1}=2I-U$. Now
$$
 Ud-T(d)U=\sum_j \big(T(de_j)-T(d)T(e_j)\big)f_j\in C\cap N_0 .
$$
Each parenthesis lies in $C\cap N_0$, so one can replace $f_j$ by
$T(f_j)$ since $N_0^2=0$. For the same reason right multiplication
by $U^{-1}$ leaves the difference unchanged. Thus
$USU^{-1}\subseteq C$ and $US'U^{-1}\subseteq B$. Trace is unchanged
by triangular compression, so this lift still covers $C$ modulo its
radical, and the sum is direct by trace nondegeneracy.

## An exact representative

Choose matrix units of the compatible $S$ and replace the metric of
$V$ by the sum of its pullbacks through all these units. This is
positive definite and makes the adjoint of $e^\lambda_{ij}$ equal
to $e^\lambda_{ji}$. Hence each effective $Y$ reduces $S$, and its
orthogonal residual commutes with $S$. The entries therefore belong
to $B$. In this metric make $m$ isometric on $K^\perp$ by an
invertible map on $H$. Use the inverse on the image followed by an
isometry back onto that image, extended by identity on its orthogonal
complement. This same filter works for every pair by (1), with zero error.

For $0<aI\le f^\dagger f\le bI$ the exact Gram factorization of $fM$
through the right marginal can be rescaled by $2/(a+b)$. The error
relative to $M$ is at most
$$
 \left\|I-\frac{2 f^\dagger f}{a+b}\right\|
 \le \frac{b-a}{b+a}.
$$
This proves item 5. The one-boundary theorem supplies item 1 with
the stated error. For a given bound on the filter this estimate
cannot generally be improved. For even $d$, the
[rank-one perturbation of the identity](peps-one-boundary.md)
$G=I+t|\Phi_d\rangle\langle\Phi_d|$ with normalized maximally entangled
$\Phi_d$ has an exact filter $G^{-1/2}$ for $M=G^{1/2}$.
Its squared condition number is $1+t$ and complementary half-spaces
attain defect $t/(2+t)$.

## Examples and distinctions

**Closed separator.** If $\dim E=1$ then $C$ consists of scalars.
The only possible unital average is the identity. Robustness requires
$B=\operatorname{End}V$, or equivalently $K=L_0\otimes V$ for
some $L_0\subseteq L$ by applying matrix units on $V$. Undoing
the quotient gives
$$
 \ker M=L_0\otimes R+L\otimes R_0 .
$$
This is a rectangle of surviving inputs in suitable bases. The
[nest criterion for exact intersection](peps-exact-gluing.md)
allows strictly more kernels.

**Coordinate support.** Suppose $M$ keeps a subset of the triples
$(l,e,r)$ with distinct orthogonal outputs. The images split by $e$
and the defect is the maximum over the blocks. Each fixed-$e$ support
must therefore be a rectangle, with the empty support allowed. A change
of basis on either interface merely reparametrizes the arbitrary
exteriors, and a change of basis on $E$ leaves the input spaces
unchanged. The check includes all 256 supports on two labels per leg
after three invertible shears. Exactly 100 pass.

**Noncommutative sector.** For two-dimensional $L,E,R$ take
$\ker M=\mathbb C(|00\rangle+|11\rangle)_{LE}\otimes R$.
Then $V=E\otimes R$, $C=\operatorname{End}(E)\otimes I_R$ and
$B=I_E\otimes\operatorname{End}(R)=C'$. An abelian $S$ cannot work,
since the required commutant inclusion forces $S=C$ by taking
commutants.

**Obstruction despite exact intersections and $C'\subseteq B$.**
Remove only $e_0 r_1$ from $E\otimes R$ for two-dimensional $E,R$.
Use the remaining ordered basis $e_0 r_0,e_1 r_0,e_1 r_1$ of $V$.
On three left rows set
$$
 m(u,v,w)=(v-Pu,w-Ju),\qquad P=E_{00},\quad J=E_{01}.
$$
The kernel is the simultaneous graph of $P,J$. The algebras are
$$
 C=\left\{\begin{pmatrix}a&b&0\\0&d&0\\0&0&d\end{pmatrix}\right\},
 \qquad B=C'=\left\{\begin{pmatrix}a&0&0\\0&a&0\\0&b&d\end{pmatrix}\right\}.
$$
Every $Q$ with factors in $C$ taking values in $B$ has
$Q(I)_{00}=0$. Indeed $Q(E_{00})$ has only its first row possibly
nonzero, so membership in $B$ forces it to vanish. The other diagonal
matrix units cannot contribute to entry $00$.

Nevertheless for arbitrary $Z\subseteq F_R\oplus F_R$ the effective
space is $Y=X\oplus Z$, where $X$ is the projection of $Z$ onto its
first coordinate. Write $Z=\{(v,Tv+w):v\in X,\ w\in W_0\}$.
For projections $A,D$ onto $X,W_0$, respectively, choose $T$ with
$DT=0$. Then
$$
 (u,v,w)\longmapsto(Au,Av,TAv+Dw)
$$
projects onto $Y$ with entries in $B$. For each fixed right tensor
its norm is finite, so (1) supplies a strict angle uniform on the left.
But for $F_R=\mathbb C$ and $Z=\mathbb C(t,1)$ with $t>0$, the
projection must be $(u,v,w)\mapsto(u,v,v/t)$. Testing its residual
in (1) on the second row with vector $(0,1,0)$ forces
$1-\varepsilon^2\le t^2$. Thus the worst defect approaches one.

The same triangular $C$ can pass, for instance if the three retained
triples are $000,110,111$. Now $B=\mathbb C\oplus M_2(\mathbb C)$
and the diagonal part of $C$ supplies the compatible sector algebra.

## Relation to prior work

* [Kastoryano, Lucia and Pérez-García, Theorem 10](https://arxiv.org/abs/1709.07691)
  derive a martingale estimate from compatible approximate boundary
  factorizations. Here the question concerns all possible exteriors
  for a single fixed separator. This stronger quantifier permits a
  converse. A particular lattice may present a much smaller collection
  of exterior spaces. Failure of the universal test does not prove
  gaplessness. A strict bound close to one also does not suffice for
  the [finite patch gap test](peps-open-patches.md).
* [Buerschaper, Theorem 2](https://arxiv.org/abs/1307.7763) proves
  intersection for compatible twisted-injective regions.
  [Şahinoğlu et al., supplement pp. 6–7](https://arxiv.org/abs/1409.2150)
  establish stability under spatial concatenation and intersection
  for MPO-injective PEPS with the stated pulling-through and inverse
  identities. Items 7 and 8 instead pair the virtual legs of two
  independent separators. They quantify over all coupled exteriors,
  which need not satisfy any symmetry or local inverse condition.
  No assertion that all MPO-injective separators pass this stronger
  test is needed.
* [Gifford, Proposition 2.5.1 and the ensuing discussion](https://arxiv.org/abs/1311.3822)
  treats finite-dimensional reduction algebras, including their
  similarity to self-adjoint algebras by a change of inner product.
  We use this familiar matrix-unit construction. Here projections
  must lie in a second, prescribed algebra $B$. Neither $C$ nor $B$
  has to be semisimple. The classical
  [Wedderburn–Mal'tsev theorem](https://encyclopediaofmath.org/wiki/Wedderburn-Mal%27tsev_theorem)
  gives a semisimple complement to the radical. The simultaneous
  argument enforces the additional commutant inclusion.
* For nonzero $M$ item 4 says that the support of $M^\dagger M$
  admits a Belavkin–Staszewski quantum Markov state with that exact
  support. Indeed the exact identity-probe product is
  $G=G_{LE}G_E^+G_{ER}$ for $G=M^\dagger f^\dagger fM$. Conversely
  any positive Gram with the same kernel is of this form for an
  invertible $f$, by transporting its metric to the range of $M$.
  The characterization of a **given** Gram by this product is
  [Bluhm, Capel, Costa Rico and Jenčová, Theorem 3.3 and Remark 3.4](https://arxiv.org/abs/2501.09708).
  Whitening on the exposed support then gives the usual direct sum
  of products from [Hayden, Jozsa, Petz and Winter, Theorem 6](https://arxiv.org/abs/quant-ph/0304007).
  This is a support question. The normalized original Gram need not
  itself be Markov. No priority claim is made.

## Verification and scope

The formalized equivalences, the dimension bounds and the filter
estimate are in namespace `TNLean.PEPS.Overlap.Robust`.

| Lean source | Entry points |
| --- | --- |
| [BoundaryAveraging](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryAveraging.lean) | `TraceLift.hasAverage`, `hasAverage_of_graph` |
| [BoundaryPencil](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryPencil.lean) | `graph_attachment`, `hasAverage_of_bounded`, `BoundedAverage.residual` |
| [BoundaryRobust](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryRobust.lean) | `Reduction.correction_iff`, `Reduction.correction_iff_test`, `Reduction.test_iff`, `robust_iff`, `robust_iff_sectors` |
| [BoundaryMask](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryMask.lean) | `discrepancy_bound`, `gluesThrough_of_sequence`, `gluesThrough_of_bound` |
| [BoundaryFlags](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryFlags.lean) | `Reduction.exists_flag_test`, `Reduction.flag_test_iff`, `Common.failure` |
| [BoundaryWitness](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryWitness.lean) | `Reduction.binary_tests`, `Reduction.binary_iff`, `Reduction.single_scaling`, `robust_iff_binary` |
| [BoundaryStack](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryStack.lean) | `triangle_gluesAll`, `gluesAll_stack`, `robust_iff_triangle`, `robust_iff_stable` |
| [BoundarySections](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundarySections.lean) | `robust_iff_sections`, `Reduction.section_tests`, `obstruction_iff` |
| [BoundaryCoupling](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryCoupling.lean) | `not_glues_couple`, `robust_iff_square`, `Reduction.square_tests`, `gluesAll_stack_iff`, `triangle_not_glues_square` |
| [BoundarySectors](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundarySectors.lean) | `HasAverage.sectors`, `Sectors.unique_rep`, `hasAverage_iff_semisimple` |
| [BoundaryFilter](../../TNLean/PEPS/ParentHamiltonian/Gap/BoundaryFilter.lean) | `uniform_of_same_kernel`, `robust_iff_exact_filter`, `robust_iff_filter`, `factorization_of_exact`, `robust_iff_factorization` |

The examples, sharpness discussion and quantum Markov terminology
are analytic interpretations outside the Lean statements. The
[rational checker](check-peps-exact-gluing.py) solves the linear test
from the physical rows of $M$, returning coefficients or a linear
functional separating the identity from the possible $Q(I)$.
The coefficient equations are linear over the rationals for the
examples, so consistency agrees over $\mathbb C$. It also checks all
225 ordered pairs of nonempty two-by-two coordinate supports by
comparing the prediction from the separate layers with direct kernel
elimination on the stack after invertible shears. Exactly 153 stacks
have universal intersection. These finite checks are independent of
the general proofs.

```bash
python3 -S docs/new-results/check-peps-exact-gluing.py
scripts/lake_build_locked.sh TNLean.PEPS.ParentHamiltonian.Gap.BoundaryFilter \
    TNLean.PEPS.ParentHamiltonian.Gap.BoundaryWitness \
    TNLean.PEPS.ParentHamiltonian.Gap.BoundaryCoupling
```
