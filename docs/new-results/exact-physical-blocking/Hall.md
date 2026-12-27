# A second obstruction from flux response

This is a proposed analytic proof for independent review. It applies to a charge-conserving locality-preserving physical refinement, even without a PEPS or a commuting-projector reference. Conservation by each individual gate is unnecessary. Electrical Hall response and intrinsic chirality are distinct questions. In particular a neutral chiral state or an invertible bosonic E8 state need not have an electric Hall response.

## Claim and hypotheses

Consider two-dimensional square spin tori of sizes $m,bm,b^2m,\ldots$ with fixed integer $b\ge2$. On-site charges have bounded integer spectra. Local dimensions, interaction ranges, strengths and overlap numbers are uniformly bounded. Each $H_N$ is charge conserving term by term, with an exactly degenerate ground projection $P_N$ of fixed rank $q$ and an $N$-independent gap above it at zero flux. At every step, add product charge eigenvectors and apply a **globally charge-equivariant locality-preserving unitary** taking the previous whole code onto the next whole code. Its conjugation must send each site algebra into a uniformly bounded neighborhood of that site's location on the fine grid. Coarse sites sit at their dilated locations with their original charges. We assume a common embedding of these unitaries in the enlarged tensor product (extra on-site spectators can be pinned). This includes bounded-depth circuits with only global charge conservation, and does not require a circuit decomposition. No relation between excited states at different sizes is needed.

Thread ordinary $U(1)$ fluxes $\theta=(\theta_1,\theta_2)$ through fixed seams of the torus. Twist each local term using a local primitive of the flat connection, meaning conjugation by on-site phases. On a nonwrapping patch different primitives differ by a constant and give the same answer on neutral operators. Choose the seam convention consistently under dilation. Let $P_N(\theta)$ be the Riesz projection continuing the ground band near zero. Then, for sufficiently large fixed $m$,
$$
  i\operatorname{Tr}P_m(0)[\partial_1P_m(0),\partial_2P_m(0)]=0.
$$
Indeed the continued **trace curvature vanishes identically close to zero** and the eigenvalue stays exactly flat there. In particular the averaged zero-field Hall curvature per ground state vanishes, and if the band remains isolated throughout the flux torus its first Chern number is zero. Evaluation of the first Chern number by integration requires the actual isolated flux family. In the gapped case the local analytic identity extends by real analytic continuation over the connected parameter torus. The integrated trace curvature divided by $2\pi$ vanishes, and so does the associated Chern-number response divided by $q$. No size-uniform gap at nonzero flux is used. We make no separate assertion about each individual member of a degenerate band.

The point is to use arbitrarily fine lattices to eliminate all derivatives of a fixed-size response, then use an algebraic obstruction at that fixed size. Only finite-order derivatives at zero are ever compared between sizes.

## 1. Local flux estimates at zero

Write $O(N^{-\infty})$ for decay faster than every power, with constants allowed to depend on each fixed derivative order and on $m$. All statements about derivatives below refer to their values at zero. For any fixed derivative order the derivatives of $P_N$ are polynomially bounded in operator norm by the resolvent formula (take a circle of radius less than half the zero-field gap). They are also polynomially bounded in trace norm, since differentiating $P_N^2=P_N$ bounds their ranks by an order-dependent multiple of $q$ inductively.

Let a neutral observable $A_N$ of polynomial norm be supported in a nonwrapping box with each side at most, say, $N/8$. Let $A_N(\theta)$ be its local twist. For every fixed positive-order derivative,
$$
  \partial^\alpha \operatorname{Tr}(P_N(\theta)A_N(\theta))\big|_0
    =O(N^{-\infty}). \tag{1}
$$
This remains true for a product of two independently neutral such observables, even at distant boxes. Put both seams a distance at least $cN$ from the boxes by an on-site gauge transformation, which simultaneously untwists the observables. Such a choice is possible separately in each coordinate because the total projected width is small. At the shifted seams the derivative $\partial_j P=i[D_j,P]$ is implemented by quasi-adiabatic continuation. A convenient fixed filter has Fourier multiplier $i/\omega$ outside a neighborhood of zero, with the sign chosen to implement this derivative and a smooth cutoff at low frequencies. For each finite $N$ it works on *some* neighborhood of zero by gap continuity with a uniform filter cutoff. The operator $D_j$ is a sum of time integrals of translates of the local terms of $\partial_j H$ along the seam. The time kernel is integrable with tails faster than any power, using the odd high-frequency extension and integration by parts.

Here are details of the locality used in differentiating. Center a box of radius $\epsilon N$ at each source term, with a fixed sufficiently small $\epsilon>0$. Replace the evolution there by the Hamiltonian restricted to the box. For real flux parameters the finite-range Lieb–Robinson bound and Duhamel's formula give a polynomial prefactor times an exponentially small error for times bounded by a small multiple of $\epsilon N$. Integrating the rest of the kernel gives $O(N^{-\infty})$. This uniform estimate extends to any fixed number of derivatives at zero. Indeed all order-$k$ derivatives of both evolutions have polynomial norm bounds, by repeated Duhamel expansion and finite moments of the filter. Apply finite differences with spacing $N^{-M}$ and Taylor remainder, choosing $M$ arbitrarily large for each desired accuracy. This argument differentiates the local **filter**, which is defined for all real fluxes whether the gap closes or not. Each truncated term is exactly the local twist of its value at zero since the restricted Hamiltonian and the differentiated source are so. Derivatives remain supported in the same box. Consequently $[D_j,A]$ and all its fixed-order derivatives are rapidly small after shifting the seams. Differentiating $i\operatorname{Tr}P[A,D_j]$ establishes (1).

Two consequences will be used. The trace curvature $\mathcal F(P)=i\operatorname{Tr} P[\partial_1P,\partial_2P]$ equals $i\operatorname{Tr}P[D_1,D_2]$ by the block decomposition relative to $P$. Truncating as above leaves only commutators with overlapping boxes, each a locally twisted neutral observable. Use (1) with slightly larger boxes. Thus all positive-order derivatives of $\mathcal F(P_N)$ are rapidly small. Also (1) applies to any polynomial-size sum of such terms.

## 2. Twist a whole refinement without a gate decomposition

Work in the final $N=b^k m$ lattice. Let $W$ be the product of the $k$ refinement unitaries, with intermediate layers on their corresponding subgrids. Conjugation $\alpha=\operatorname{Ad}_W$ sends each padded input site algebra to an output box of radius $R=O(N/m)$ by a geometric sum of propagation distances. Choose $m$ large enough that all boxes below, including their fixed-factor enlargements, have widths below $N/8$. The inverse is equally local by commutation with distant input algebras.

For each input site $x$, twist the image of its full matrix algebra by the output gauge on its box, choosing the primitive to vanish at $x$. This defines $\alpha_\theta$ on each site. In a larger nonwrapping box containing these neighborhoods, let $G_{\rm in}(\theta),G_{\rm out}(\theta)$ be the two local gauge unitaries for a common primitive. For operators $A$ supported in the corresponding interior,
$$
 \alpha_\theta(A)= G_{\rm out}(\theta)\,
 \alpha\big(G_{\rm in}(\theta)^* A G_{\rm in}(\theta)\big)
 G_{\rm out}(\theta)^*. \tag{2}
$$
Indeed, on a single site the primitive changes by a constant and global equivariance cancels the extra two rotations. Nearby site images thus commute by a shared formula and distant ones have disjoint support. The site maps extend to a unital $*$-homomorphism of full matrix algebras of equal dimension, hence an isomorphism by simplicity. Equation (2) follows on the whole interior by multiplication. In particular every twisted neutral local input maps to the local twist of its zero-field image.

Choose a smooth implementing unitary $W(\theta)$ of determinant constant near zero, with $W(0)=W$. Such a local lift follows by choosing a smooth vector in the image of one rank-one matrix unit, using the other matrix units for the frame and adjusting an overall phase. The generators $K_j=(\partial_j W)W^*$ are traceless and are **sums of local twists of neutral operators**. Here is why the latter point holds even if the global unitary has no known circuit decomposition.

Fix an output site $y$ and a fixed matrix unit $e_{ab}$ in a charge eigenbasis there. Differentiating (2) on a box large enough for $\alpha_\theta^{-1}(e_{ab})$ and its forward support, freezing this preimage at the differentiation point, gives
$$
 [K_j,e_{ab}]=[D_y,e_{ab}],\qquad
 D_y=(\partial_jG_{\rm out})G_{\rm out}^*-
        \alpha_\theta((\partial_jG_{\rm in})G_{\rm in}^*).
$$
Use the input gauge only on a neighborhood of $y$ containing the inverse support. The gauge generators are sums of charges with fixed integer weights times $i$, and their images are locally twisted and neutral. Thus $D_y$ is itself a local twist with polynomial norm. Let $\mathcal E_y$ be normalized partial trace at $y$ tensored with identity. Averaging over the site algebra gives
$$
  K_j-\mathcal E_y K_j=D_y-\mathcal E_y D_y.
$$
Order the sites arbitrarily. Since full normalized trace of $K_j$ is zero,
$$
  K_j=\sum_y \mathcal E_{<y}(D_y-\mathcal E_y D_y).
$$
These conditional expectations commute with on-site phases and cannot enlarge supports. This proves the claimed decomposition and polynomial bounds on all fixed derivative orders, also for $W$ by $\partial_j W=K_j W$.

## 3. Compare the fine and coarse projections

Define
$$
   Q_N(\theta)= W(\theta)^*P_N(\theta)W(\theta),\qquad
   R(\theta)=P_m(\theta)\otimes |0\rangle\langle0|_{\rm anc}.
$$
At zero these agree. On the padded space put
$$
   M(\theta)=(H_m(\theta)-E_m)^2
                  +\sum_a (1-|0_a\rangle\langle0_a|),
$$
with $E_m$ the zero-field ground eigenvalue. The square is taken on the old spins only. Expand it into products of at most two terms. After lifting, (1) and the equality at zero show that $\operatorname{Tr}Q_N M$ and **every derivative** at zero are $O(N^{-\infty})$. This step works without frustration freeness. For small real $\theta$ at fixed $m$ one has $M\ge c_m(1-R)$ with $c_m>0$ independent of $N$. The gap at this *fixed* size suffices.

To pass to derivatives without differentiating an inequality, use the exact identity
$$
  \operatorname{Tr}Q_N M=\|(H_m(\theta)-E_m)Q_N\|_2^2+
       \sum_a\|(1-|0_a\rangle\langle0_a|)Q_N\|_2^2
$$
in Hilbert–Schmidt norm. Along any fixed direction the vector of all these residuals vanishes at zero. In derivative order $2p$ of its squared norm, the central binomial term is the norm squared of the $p$th derivative times $\binom{2p}{p}$. Every other term contains a lower-order derivative, rapidly small by induction, times a polynomially bounded one. The same holds for mixed derivatives by polarization. Hence all jets of $M Q_N$ are rapidly small. The operator $(M+R)^{-1}(1-R)$ has bounded derivatives at zero for fixed $m$, since it is block diagonal in the number of failed ancilla checks and all nonzero blocks have a uniform inverse bound. Its product with $M$ is $1-R$. This proves rapid smallness of all jets of $(1-R)Q_N$. Finally
$$
  \|Q_N-R\|_2^2=2\|(1-R)Q_N\|_2^2
$$
by equal ranks. Applying the same derivative argument shows rapid smallness of all jets of $Q_N-R$. The comparison does not pay the dimension of the enlarged Hilbert space.

In particular $(H_m(\theta)-E_m)P_m(\theta)$ has zero Taylor coefficients to every order, by comparing the residual to $R$ and taking $N\to\infty$. Analyticity at fixed $m$ makes it identically zero near the origin. Moreover $\mathcal F(Q_N)$ has the same jets as $\mathcal F(P_m)$ up to rapidly small errors. Under this change of frame its difference from $\mathcal F(P_N)$ is the exterior derivative of the connection change $-i\operatorname{Tr}P_N\,dW W^*$, as follows by replacing a local orthonormal frame $V$ by $W^*V$ in $i\operatorname{Tr}V^* dV$. All positive derivatives of the connection change are rapidly small by (1). Therefore **every nonconstant Taylor coefficient of the fixed-size curvature vanishes**. At fixed $m$ it is analytic and hence constant near zero.

## 4. A constant curvature cannot survive

Set $z_j=e^{i\theta_j}$. Integer charges make $H_m-E_m$ a Laurent-polynomial matrix. Its kernel has dimension $q$ near zero. On the real flux patch, a nonzero maximal minor and kernel elimination give a rational frame $B(z)$ of that kernel. Larger minors vanish identically, since a Laurent polynomial vanishing on a real open patch of the unit torus is zero. Replace complex conjugation of coefficients and variables on the unit torus by conjugation of coefficients and inversion of variables, obtaining a rational adjoint $B^\sharp$. Then $C=(B^\sharp B)^{-1}B^\sharp$ is rational and the orthogonal projection on the patch is $BC$. From $CB=I$,
$$
 i\operatorname{Tr}P\,dP\wedge dP=i\,d\operatorname{Tr}(C\,dB).
$$
The quadratic connection term has zero trace by antisymmetry. If the curvature has constant coefficient $c$ in $d\theta_1\wedge d\theta_2$, this equality is a rational identity with left side $-c\,dz_1/z_1\wedge dz_2/z_2$. Choose positive generic weights $a_1,a_2$ so that every denominator has a unique lowest weighted monomial. On $|z_j|=t^{a_j}$ for small $t>0$ that monomial dominates uniformly, so the rational primitive is smooth there. Its exterior derivative integrates to zero on this closed torus, whereas the logarithmic form integrates to $(2\pi i)^2$. Hence $c=0$. No bundle continuation through singularities of the physical flux family was invoked.

## Prior inputs and what this argument adds

[Hastings and Michalakis](https://arxiv.org/abs/1306.1258) establish Hall quantization using locality and zero-flux gap hypotheses. [Bachmann, Bols, De Roeck and Fraas, Proposition 1.2](https://arxiv.org/abs/1707.06491) prove asymptotic constancy of curvature under their global gap hypothesis. [Kapustin and Fidkowski](https://arxiv.org/abs/1810.07756) use algebraicity for commuting projectors. Locality of inverse automorphisms is a basic fact of [quantum cellular automata](https://arxiv.org/abs/quant-ph/0405174). Here the proposed new ingredient is that exact symmetry-preserving refinement promotes fine-lattice insensitivity to flatness and constant curvature on a *fixed finite coarse lattice*, even without assuming gap control throughout the flux torus. The rational primitive only needs a neighborhood. This argument has not been mechanized. It fails if the refinement breaks charge conservation, if only boundary densities refine, or if the refinement error at a fixed coarse scale is merely small.
