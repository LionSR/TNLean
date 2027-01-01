# Measuring the two columns on a lattice

This appendix to [the inverse theorem](finite-shift-spectra.md) separates
the local lattice Hamiltonian, the finite alphabet for its order-$n$
shifts, and a finite matrix test for calibrated transfers.

## Which parts can you measure?

The steps below separate measurements from assumptions. A transfer
matrix gives eigenvalues. An energy scale is still needed to turn
them into scaling dimensions.

| Start with | What follows | What makes the step possible |
| --- | --- | --- |
| All boundaries of one open MPO | Test stacking and a specified endpoint phase at finitely many lengths | The [rectangular rank plateau](open-rectangle-reconstruction.md), stacking coproduct and a nonzero response |
| An insertion $X$ on any finite patch | The pieces $\sum_b P_{g+b}XP_b$ carrying charge $g$ on the symmetry support | Character projectors $P_b$ for the shift action |
| Traces of powers with a shift inserted | All nonzero transfer eigenvalues in each sector, with multiplicity | A commuting transfer matrix, Fourier inversion and a bound on the number of nonzero roots |
| Twist minima and phases with one common labelling | The integral charges, energy and spin, then vertex products up to phases | [The lift](finite-shift-spectra.md#why-order-three-works), the perfect spin pairing and torus kinematics |

A physical insertion can change a charge. It need not define an
action on a chosen virtual bond. A nilpotent block can even disappear
from every trace of a positive power. The last step uses information
about the theory in addition to these open and closed experiments.

## A rotor and an integer link

Use $N$ sites with lattice spacing one and $d$ components. The configuration
is a lifted field $\Phi_{j+N}=\Phi_j+2\pi w$, $w\in\mathbb Z^d$, modulo
global translation by $2\pi\mathbb Z^d$. Equivalently, choose site
angles $\phi_j\in[0,2\pi)^d$ and integer links $\ell_j$ so that

$$
 D\Phi_j=\Phi_{j+1}-\Phi_j=\phi_{j+1}-\phi_j+2\pi\ell_j,\qquad
 w=\sum_j\ell_j.
$$

Starting with $\Phi_0=\phi_0$ reconstructs the lift. The quantum Hilbert
space uses the counting measure on windings and Lebesgue measure on
each quotient. The local chart is a tensor product of rotors and
integer links. Derivatives in the lifted coordinates include the
adjacent link changes when a rotor crosses a chart edge. This fixes
their domain without imposing separate periodic conditions on each
link sector.

Let $G$ be a real positive symmetric matrix and $\Theta$ real
antisymmetric. With $p_j=-i\partial_{\Phi_j}$,
$\bar D\Phi_j=(\Phi_{j+1}-\Phi_{j-1})/2$ and $|v|^2_A=v^TAv$ take

$$
 H_N=\frac1{4\pi}\sum_j\left(
   |2\pi p_j-\Theta\bar D\Phi_j|^2_{G^{-1}}
   + |D\Phi_j|^2_G\right).
$$

The central difference in the first term is important for the
calculation below. This is a modified Villain regulator with infinite
local Hilbert space. The construction builds on the free lattice
boson in Seifnashri [§2](https://arxiv.org/pdf/2601.14359)
and the shift defects in Argurio, Galati and Godechal
[§4](https://arxiv.org/pdf/2604.09126).

Write $\Phi_j=q+2\pi j w/N+r_j$, $\sum_j r_j=0$, and
$p_j=m/N+\pi_j$ with $\sum_j\pi_j=0$. Here $q$ is an angle and $m$
its total integer momentum. Orthogonality to constants splits off
the zero modes. On periodic fluctuations the two skew matrices
$\Theta$ and $\bar D$ commute. Their product is symmetric. Multiplication by

$$
 U(r)=\exp\left(\frac{i}{4\pi}\sum_j r_j^T\Theta\bar D r_j\right)
$$

conjugates the zero-field fluctuation Hamiltonian to the one above.
Rescaling $r$ by $G^{1/2}$ leaves $d$ standard harmonic chains. This
unitary diagonalization also specifies a self-adjoint Hamiltonian,
for example by closing the finite sums of the charge and oscillator
basis vectors. With the common oscillator vacuum energy removed,

$$
 \frac{N}{2\pi}(E-E_{\rm vac})=
 \frac12 Q(m,w)+
 \sum_{k=1}^{N-1}\sum_{\alpha=1}^d
    \frac{N}{2\pi}\omega_k\, n_{k,\alpha},\qquad
 \omega_k=2\sin(\pi k/N),
$$

$$
 Q(m,w)=|m-\Theta w|^2_{G^{-1}}+|w|_G^2,\qquad s(m,w)=m\cdot w.
$$

Translation rotates $q$ by $2\pi w/N$ and shifts the fluctuations
cyclically. The oscillator ground state is invariant. The two ends
of the dispersion give the left and right towers. Indeed the rescaled
frequency is at least $2\min(k,N-k)/\pi$, so every fixed rescaled
energy window uses only finitely many mode indices from either end,
uniformly in $N$. For a level-$n$ spatial twist $a$, allow
$w\in\mathbb Z^d+a_w/n$ and impose the quasi-periodic zero-mode
condition $m\in\mathbb Z^d+a_m/n$. The same calculation gives
$f(a)=2n^2\Delta_{\min}(a)$ already at finite $N$. Alternatively, in
the untwisted ring restrict $(m,w)$ modulo $n$ and twice the minimum
rescaled energy is $f(a)$. These are two different measurements with
the stated normalization.

## Local fields and their scaling limit

The energy calculation alone would leave an operator question. There
is a strictly local representative of each charged primary. At site $j$
multiply by $\exp(i m\cdot\phi_j)$ and increase the outgoing integer
link by $w$. Call this unitary $O_x(j)$ for $x=(m,w)$. Its support
is one site and one link. We give the correlation limit for a fixed
finite list of these fields at distinct ordered Euclidean times, on a
cylinder of circumference $2\pi$. Time is measured with the rescaled
Hamiltonian above. No assertion of pointwise convergence at contact is
needed.

**Zero modes.** Number sites from $0$. Increasing the link changes
$\Phi_l$ by $2\pi w\,1_{l>j}$ in the lift with unchanged initial
angle. Thus it shifts $q$ by $b_j w$ and the fluctuations by $\rho_l w$,
where

$$
 b_j=\pi(1-1/N)-2\pi j/N,\qquad
 \rho_l=2\pi(1_{l>j}-l/N)-b_j,\qquad
 D\rho_l=2\pi(\delta_{lj}-1/N).
$$

On an incoming charge $y=(p,v)$ the outgoing charge is $x+y$.
Writing the multiplier in the outgoing coordinates and translating
the incoming plane wave gives the factor

$$
 e^{-i\pi(1-1/N)p\cdot w}\,
 e^{i(2\pi j/N)(s(x)+B(x,y))}.
$$

The first term tends to the cocycle $(-1)^{p\cdot w}$. Its commutator
is $(-1)^{B(x,y)}$. The second term has exactly the difference of the
outgoing and incoming spins. Between consecutive insertions the charge
$y$ propagates by $\exp(-\delta t\, Q(y)/2)$.

**Oscillators.** Work in the basis obtained by removing $U$. In
$U^*O_x(j)U$ the two quadratic phases combine to give
$\exp(-i(r_j+r_{j+1})^T\Theta w/2)$. Indeed $\bar D\rho$ is the mean
of the two neighbouring delta functions times $2\pi$ minus a constant.
The term quadratic in $w$ vanishes by antisymmetry. Thus the fluctuation
part multiplies by
$\exp(i m^T r_j-i(r_j+r_{j+1})^T\Theta w/2)$ after translating by
$\rho w$. Normalize each field by dividing by the vacuum expectation
of this fluctuation part. It is a nonzero Gaussian times a phase and
is independent of $j$. This is the normal ordering convention.

For $\theta_k=2\pi k/N$ the normal ordered exponential has annihilation
coefficient

$$
 A_{x,j,k}=i\sqrt{\frac{\pi}{N\omega_k}} e^{i\theta_k j}
 \left[
 G^{-1/2}\left(m-\frac{1+e^{i\theta_k}}{2}\Theta w\right)
 - e^{i\theta_k/2}G^{1/2} w
 \right],
$$

and creation coefficient $-\overline{A}_{x,j,k}$. To verify the formula,
the annihilation coefficients at site $l$ of $G^{1/2}r_l$ and
$G^{-1/2}\pi_l$ are respectively
$\sqrt{\pi/(N\omega_k)}e^{i\theta_k l}$ and
$-i\sqrt{\omega_k/(4\pi N)}e^{i\theta_k l}$.
The translation uses
$\sum_l\rho_l e^{i\theta_k l}=2\pi e^{i\theta_k j}/(e^{-i\theta_k}-1)$.

Put $p_{L,R}(x)=(G^{-1/2}(m-\Theta w)\pm G^{1/2}w)/\sqrt2$.
When $2\pi j/N\to\sigma$, the coefficients at $k$ and $N-k$ tend for
fixed $k>0$ to $i e^{ik\sigma}p_R(x)/\sqrt{k}$ and
$i e^{-ik\sigma}p_L(x)/\sqrt{k}$. The oscillator contribution between
a later field $(x,j)$ and an earlier one $(y,l)$ is the exponential of

$$
 -\sum_{k=1}^{N-1} A_{x,j,k}\cdot\overline{A}_{y,l,k}
          e^{-N\omega_k\delta t/(2\pi)} .
$$

The summands are bounded in modulus by a constant times
$e^{-2h\delta t/\pi}/h$ for $h=\min(k,N-k)$. The bound is summable
uniformly for positive time gaps bounded away from zero. The limit
of the exponential is therefore

$$
 (1-e^{-\delta t-i\delta\sigma})^{p_L(x)\cdot p_L(y)}
 (1-e^{-\delta t+i\delta\sigma})^{p_R(x)\cdot p_R(y)}
$$

with the logarithm given by its series in the unit disk. Multiplying
over pairs gives the full oscillator expectation by Wick's rule.
Combining with the zero-mode factors and total charge conservation
gives the ordered vacuum correlations of the standard torus vertices.
Their opposite-charge products generate the Heisenberg currents
because the real charge vectors span both chiral spaces. This also
exhibits why equality of the two Gram forms determines the local
theory in this model.

## A finite MPO inside the compact rotor

Here is the microscopic part of the experiment. It works at every integer
order $n\ge 2$. First take one boson. At site $j$, split the angular
variable into a clock and a remainder
$\phi_j=(2\pi/n)(c_j+u_j)$ with $c_j\in\{0,\ldots,n-1\}$ and $0\le u_j<1$.
Denote the least nonnegative residue by $[\,\cdot\,]_n$. The real bond
increment is $\Delta\phi_j=\phi_{j+1}-\phi_j+2\pi\ell_j$, $\ell_j\in\mathbb Z$.
Write it uniquely as

$$
 \frac{n}{2\pi}\Delta\phi_j
 =u_{j+1}-u_j+[c_{j+1}-c_j]_n+n h_j+n^2 k_j,\qquad
 0\le h_j<n,\quad k_j\in\mathbb Z .
$$

This is an invertible change of local coordinates. The shift by $2\pi/n$
adds one to every $c_j$ modulo $n$ and fixes $u,h,k$. The winding phase
$\exp(2\pi i w/n)$ depends only on $c,h$, since the remainders telescope.
Thus both symmetries act on a local alphabet of $n^2$ letters. The boson
Hamiltonian still acts on the infinite-dimensional space.

### Read the anomaly with two open intervals

Set $\zeta=\exp(2\pi i/n^2)$. Let $U_b(I)$ shift the clocks by $b$ on
the sites of $I$, and let $W_a(J)$ multiply by
$\zeta^{a\sum_{j\in J}([c_{j+1}-c_j]_n+n h_j)}$ on the bonds of $J$.
The $n$th power on an open path from $l$ to $r$ telescopes to

$$
 W_a(J)^n=\exp\big(2\pi i a(c_r-c_l)/n\big).
$$

If $I$ contains $r$ but not $l$, then
$W_a(J)^n U_b(I)=\exp(2\pi i ab/n)\,U_b(I)W_a(J)^n$.
On a ring the endpoint phase disappears. For $d$ bosons take products
over coordinates, replacing $ab$ by the dot product. This reads exactly
the phase $t(a,b)$ at any level $n$.

Here is the convention using a single endpoint and a closed shift.
A ket translation $U_b$ of the rotor acts on a momentum eigenstate
by $e^{-2\pi i b m/n}$. Thus for flux $a=(a_m,a_w)$ the operator
$D_a=W_{a_m}U_{-a_w}$ on the ring acts on charge $x=(m,w)$
by $\exp(2\pi i B(a,x)/n)$. The right endpoint
$Y_a=\exp(2\pi i a_m c_r/n)$ above satisfies

$$
 D_a Y_a=\exp(2\pi i a_m a_w/n)\,Y_a D_a.
$$

This uses the stated endpoint of the repeated winding patch. Attaching
an arbitrary charged operator to an end could alter this reading.
Closing a string with no marked end loses precisely this test.

### The entire centre from one open end

There is also a direct way to get the bulk from this MPO. It needs
no conformal spectrum. Work with the representatives $0,\ldots,n-1$
in each coordinate and write
$h(u,v)=(u+v-[u+v]_n)/n$ for the vector of carries.

On the clock interval $[l,r]$ take all internal bonds for the winding
phase and **retain $nh_r$ on the last link**. In other words, use

$$
 \widetilde W_a=\zeta^{a\cdot\left(
 \sum_{j=l}^{r-1}[c_{j+1}-c_j]_n+n\sum_{j=l}^r h_j\right)}.
$$

This last factor allows a reading from the open coefficients below.
Its $n$th power is one. Translating all clocks in the interval leaves
the internal differences and the link labels unchanged. Thus
$\widetilde W$ commutes with $U$ on the same interval. Put
$D_a=\widetilde W_{a_m}U_{-a_w}$. Fusing two such patches gives

$$
 D_aD_b=Y_r(h(a_m,b_m))Y_l(h(a_m,b_m))^{-1}D_{a+b},
 \qquad Y_j(u)=\exp(2\pi i\,u\cdot c_j/n).
$$

At the right end compare $D_a(D_bD_c)$ to $(D_aD_b)D_c$. The carry
sums agree. Moving $D_a$ through $Y_r(h(b_m,c_m))$ leaves the phase

$$
 \omega(a,b,c)=e\big(a_w\cdot h(b_m,c_m)/n\big),
 \qquad e(x)=\exp(2\pi i x).
$$

The left end gives its inverse. The carry identity
$h(u,v)+h([u+v]_n,w)=h(v,w)+h(u,[v+w]_n)$ proves the cocycle
equation. This fixes the orientation convention for the associator.
For any subgroup $F\subset L/nL$ restrict the same calculation to $F$.

In flux $a\in F$, the projective multiplier for the time action is
$\omega(a,b,c)\omega(b,c,a)/\omega(b,a,c)=\omega(a,b,c)$ by symmetry
of the carry. A complete set of projective characters is

$$
 \chi_{a,p}(b)=e\left(\frac{a_w\cdot b_m}{n^2}+
                        \frac{B(p,b)}{n}\right),\quad
 p\in L/K,\qquad
 K=\{p\in L:B(p,F)=0\bmod n\}.
$$

Indeed the ratio of the product at $b,c$ to the value at $b+c$ is the
multiplier. Dividing by the solution $p=0$ leaves precisely an
ordinary character of $F$. The spin is $\chi_{a,p}(a)$ and the mutual
braiding is $\chi_{a,p}(b)\chi_{b,q}(a)$. For $x=p+a/n$, $y=q+b/n$
these equal $e(s(x))$ and $e(B(x,y))$ respectively. These expressions
depend only on $x,y$ modulo $K$. They give all of $K^*/K$, with
$K^*$ dual for $B$, since $K^*/L=\{a/n+L:a\in F\}$. The mutual braiding is perfect,
so it determines addition by multiplication of its rows. This
recovers the pointed centre from the patch and its marked electric
subgroup $L/K$ from zero flux.

The standard projective-character formulas are recalled in
[Mignard and Schauenburg, §§3–4](https://arxiv.org/pdf/1708.02796#page=6).
In the [partition function convention](finite-shift-defects.md#cycle-exchange-and-shear)
the time insertion includes the extra junction phase
$e(a_m\cdot b_w/n^2)$. It is constant over the electric labels in
each flux. Keeping this phase explicit makes the two conventions
agree.

### How large must the open coefficient space be?

For one boson set $d_n(p,q)=[q-p]_n$. A direct sum of MPO blocks has
virtual indices $(a,b,p)$ with all entries in $\mathbb Z/n$ and the local
matrix entry from $(a,b,p)$ to $(a,b,v)$

$$
 \delta_{p,c}\,\delta_{c',[c+b]_n}\,\delta_{h',h}\,
 \zeta^{a(d_n(c,v)+n h)}.
$$

Different $(a,b)$ blocks do not mix. Closing a specified block reads
$U_b W_a$ on the ring. Opening it keeps the starting clock and a free
clock after the last site. The rank of the full open table for this
particular tensor is

| Physical length through | One layer | Two or more layers |
| --- | ---: | ---: |
| 1 | $n^3$ | $n^3$ |
| 2 or more | $n^2(1+n(n-1))$ | $n^4$ |

For $d$ coordinates raise the entries to the $d$th power. The table
counts a simultaneous space of coefficients in the sense of
[open rectangle reconstruction](open-rectangle-reconstruction.md).
It does not minimize over all realizations of the same periodic shifts.

To see the bound, record the uniform output shift $b$, the first and last
input clocks $p,q$, and

$$
 E=\sum_{j<L}d_n(c_j,c_{j+1})+n\sum_{j\le L}h_j\pmod{n^2}.
$$

All nonzero rows have this form. The residue of $E$ modulo $n$ is
$q-p$, leaving $n$ choices. Each layer shifts all clocks by a constant,
so every internal difference is unchanged. Subsequent layers can therefore
read only these four labels. Length two realizes every such record.

For fixed $b,p$, use the Fourier characters of the free part of $E$.
A single layer with $a=0$ has rank one. For $1\le a<n$ the possible
right endpoints give the circulant matrix
$C_a(q,v)=\zeta^{a d_n(q,v)}$ up to invertible diagonal factors. Its
eigenvalues are geometric sums with nonzero numerator $1-\zeta^{an}$.
The $n$ modes in $E$ are independent, giving $1+n(n-1)$ for each $b,p$.
To recover every mode with two layers, give the first layer shift zero
and index $a_1=1$, and the second shift $b$ and index $a_2=[a-1]_n$.
Fix the second right endpoint. Vary the first right endpoint to obtain
the invertible matrix $C_1$ in every Fourier mode $a$. At length one
$q=p$ and only the Fourier transform in $h$ is needed. Products of
the one-coordinate tests achieve the stated ranks at the same lengths
and heights, also for $d>1$.

## From open data to a finite transfer test

**Certify the shift law.** The open rectangular table here includes all
positive lengths and all positive stacking heights through the chosen
cutoffs. Retain both indices at each virtual cut. An equality
$\operatorname{rank}(n,m)=\operatorname{rank}(n+1,m+1)$ is the
two-direction condition in [#11699](https://github.com/LionSR/TNLean/pull/11699).
Its conclusion gives the simultaneous image space $V$ and the coproduct
$\delta$ that splits a physical matrix product at the intermediate
index. The marked words through length $n$ span $V$. Indeed their images
under observation through height $m$ already have rank $\dim V$.
Products of boundary labels are $(f\otimes g)\delta$, so any proposed
multiplication law on those labels can be tested at these lengths.
Here the plateau begins at $(2,2)$. At order three the successive ranks
at $(1,1),(2,1),(2,2)$ are $27,63,81$ for one coordinate.
A single row of closed periodic traces would not certify the open law.

**What the two-site test measures.** For fixed $a,b,c$ take
$P=D_a$ on the open interval and $Y=Y_r(h(b_m,c_m))$. Both are
boundary readings. Indeed a matrix coefficient of $P$ uses the
record $(b_{\rm shift},p,q,E)$ above with
$b_{\rm shift}=-a_w$ and value $\zeta^{a_m\cdot E}$. The right
operator uses shift zero and depends on $q$. The two-layer rank
proof supplies all functions of these records. Thus scalar
commutation $PY=zYP$ at lengths one and two suffices at every length.
A nonzero $YP$ at a tested length pins down $z$. Here both factors
are unitary. The [finite junction theorem](../../TNLean/MPS/Operator/Boundary/ChargePatch.lean)
proves this test and uses it to recognize the projective characters.

In additive exponents of denominator $n^2$ a proposed character row
$\lambda$ at flux $a$ passes when the observed scalar for each $b,c$
is

$$
 z=\zeta^{\lambda(b)+\lambda(c)-\lambda(b+c)} .
$$

The [character classification](../../TNLean/Algebra/ChargeJunction.lean)
proves for the full level that this is exactly a unique class
$x\bmod n^2L$ with $x\bmod nL=a$. In the coordinates above $x=a+np$.
Every complex projective character here has values among the $n^2$th
roots since its $n$th power is an ordinary character of a group killed
by $n$. These finite tests assume calibrated fusion endpoints. An
arbitrary choice of right operators does not specify junctions.

**Close the patch before resolving charge.** The patch $D_a$ has the
two endpoint factors in its fusion law. For the transfer use instead
the *periodic* reading of the same open tensor. For one coordinate,
with first clock $p$ and last clock $q$, it is

$$
 D^\circ_a=\zeta^{a_m d_n(q,p)}D_a .
$$

The added phase completes the last bond. The exponent of the winding
operator is now a multiple of $n$. Thus
$D^\circ_aD^\circ_b=D^\circ_{a+b}$ exactly, including at length one.
The closure is a fixed boundary functional selecting a block and
taking its trace, so it still belongs to the open reconstruction.
The endpoint commutation phase is unchanged, since the endpoint is
diagonal. The periodic operators, the open patches and their right
endpoints play three different roles.

**Insert at the cut.** Write $D_\psi$ for these charge shifts with
$\psi=\psi_a$, $\psi_a(x)=e(B(a,x)/n)$. More generally use any
family of boundary readings obeying the same multiplication law.
On the measured support,
$D_\psi D_\chi=D_{\psi+\chi}$ and $P=D_0$ is the identity. The ambient
matrix $P$ can be a proper idempotent. The exact intervention theorem of
[the rectangle construction](../../TNLean/MPS/Operator/Boundary/RectangleIntervention.lean)
says that, if the zero character endpoint is a stack unit, every
two-layer coefficient with $X$ between the layers lies in
$\operatorname{im}\delta$ precisely when $PXP$ commutes with **all**
boundary readouts. This suffices for commutation with the shifts.
The full set of endpoints may be larger. We use only shift commutation
for the transfer.

For charge labels in a finite abelian group $A$, put

$$
 P_a=\frac1{|A|}\sum_{\psi\in\widehat A}\psi(-a)D_\psi .
$$

These idempotents are pairwise disjoint, sum to $P$, and satisfy
$D_\psi P_a=P_aD_\psi=\psi(a)P_a$. For *any* physical insertion $X$,
including one supported strictly inside the interval, form

$$
 \mathcal R_\psi(X)=\{\psi(a-b):P_aXP_b\ne0\}.
$$

One may detect a nonzero block $F$ by $\operatorname{Tr}(F^\dagger F)$.
The set is exactly $\{z\}$ iff $PXP\ne0$ and
$D_\psi XP=zPXD_\psi$. Sandwich by $P_a,P_b$ for necessity of the
block condition and sum over them for sufficiency. The zero insertion
gives the empty set. The right endpoint $Y_a$ above gives the twist
phase without requiring a basis of primary states.

This tests genuine local operators as well. For the microscopic
primary $O_x(j)$ with $x=(m,w)$, the angular multiplier contributes
$e(a_w\cdot m/n)$ under the clock shift. Raising the link contributes
$e(a_m\cdot w/n)$ under the winding phase. Thus

$$
 D^\circ_a O_x(j)=\psi_a(x)\,O_x(j)D^\circ_a .
$$

For an entirely finite signal version, multiply by $e(m\cdot c_j/n)$
and add $w$ to $h_j$ modulo $n$. Dropping the remainder multiplier
and the integer spectator carry keeps this commutation law. It need
not keep the energy matrix elements of the continuum primary. For
a product at finitely many sites the detected charges add. For an
arbitrary operator on those sites, expansion in matrix units and
the block test above recover all nonzero charge differences.

**Keep the joint response.** Recording the sets $\mathcal R_\psi$
separately loses correlations. For $A=(\mathbb Z/2)^2$, the full set
of four charge differences and the subset of three nonzero differences
have the same image under each character. Both patterns occur by
summing matrix units out of sector zero when all sectors are present.

Instead average the conjugated insertion itself. On the support,
even for a singular $P$,

$$
 X_g=\frac1{|A|}\sum_{\psi\in\widehat A}
     \psi(-g)D_\psi X D_{-\psi}
     =\sum_b P_{g+b}X P_b.
$$

Multiplication on the right by $P_b$ gives exactly that block.
In particular $X_g$ is nonzero if and only if at least one transition
of difference $g$ occurs. Thus

$$
 \sum_g X_g=PXP,\qquad (XPY)_g=\sum_b X_{g-b}Y_b .
$$

The [physical component identities](../../TNLean/MPS/Operator/Boundary/ChargeTwist.lean)
give a grading of arbitrary supported insertions. In the clock model
the measurement is local even though the formula uses full rings.
The clock shifts act site by site and the winding gates are commuting
diagonal functions of adjacent clocks and a link. Gates on bonds
disjoint from the support cancel under conjugation. Hence a component
of an interval operator extends its support by at most one site
on either side. No such range bound is assumed for a general MPO.

**Read a transfer spectrum.** A transfer matrix $T$ commuting with the
shifts gives

$$
 \operatorname{Tr}((P_aT)^j)=
 \frac1{|A|}\sum_{\psi\in\widehat A}\psi(-a)
                \operatorname{Tr}(D_\psi T^j),\qquad j\ge1.
$$

If $K$ bounds the number of nonzero eigenvalues with algebraic
multiplicity in every sector under comparison, $j=1,\ldots,K$ suffice.
Pad with zeros to length $K$ and use Newton identities. The physical
matrix dimension is always a valid bound. This works without
diagonalizability. It does not recover nilpotent blocks. To infer
$f$, prescribe how to convert a nonzero eigenvalue to an energy and
verify that the sector minima agree with the calibrated lattice minima.

**Why the calibration can be exact.** In the rotor example use a finite
spectral projection of $H_N$ retaining at least one lowest state in every
charge class. An explicit threshold in units $N(E-E_{\rm vac})/\pi$ is
the largest $Q$ on the centered representatives of $L/nL$ in a basis.
All sublevel spaces at fixed $N$ are finite dimensional. Take
$T=\exp[-\beta N(H_N-E_{\rm vac})/\pi]$ on the selected space and zero
on its complement. Then $-\log(\lambda)/\beta$ gives the required
energy for every nonzero transfer eigenvalue $\lambda$.

This transfer can be used in a finite matrix experiment with the actual
open signal operators. The full space factors as the finite clock-link
alphabet on the chain times a spectator space, and the open operators
are the identity on the spectators. Expand a finite basis of the selected
space in the signal basis. Only finitely many spectator vectors occur.
Their span suffices for every product of signal operations and the
projected transfer. One can embed that span in a finite product of
spectators, tensor the MPO with local identities, and extend the transfer
by zero. Neither the change of spectator basis nor the spectral projection
is claimed to be local. The underlying Hamiltonian is local with
infinite on-site dimension. This gives exact finite spectral tests and
a finite-alphabet MPO, without claiming a fixed finite-dimensional
spin-chain regulator for the whole continuum.
