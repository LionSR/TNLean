# Exact physical blocking and chirality in two dimensions

Research note for independent review, 27 December 2026. The main result is a proposed theorem. The operator lemmas linked below have machine-checked proofs. The entropy and lattice arguments are mathematical proofs in this note.

## What changes if a tensor network is an exact fixed point?

A bulk gap makes far-away processes through excited states small. An exact refinement can move the same processes arbitrarily far apart without changing their amplitude, so they must vanish **exactly**. The remaining question is how to turn that statement into a genuinely local parent in two dimensions. A winding cylinder is too long to serve as a local term.

Here is one answer. Suppose the old spins and an auxiliary state are encoded by **one isometry per disjoint block**. The auxiliary state can itself be entangled across the entire lattice. If the full code is reproduced exactly, the following theorem constructs a commuting-projector parent. The original local checks can be noncommuting. No inverse for a PEPS tensor, choice of topological sector, reference commuting model, or assumption on the boundary entanglement Hamiltonian enters.

### Theorem

Let $N_j=b^jN_0$, $b\ge 2$ an integer. On the $N_j\times N_j$ spin tori use a fixed local dimension and a fixed translation-invariant, finite-range frustration-free Hamiltonian. Take the translates of finitely many positive terms, of common minimum zero. Let $P_j$ be its full nonzero ground projection, and assume a uniform positive spectral gap above it. Fixed unit cells are allowed. Require the following exact physical blocking at every step, writing $\rho_j=P_j/\operatorname{Tr}P_j$.

$$
 \rho_{j+1}=V_j(\rho_j\otimes|\eta_j\rangle\langle\eta_j|)V_j^\dagger,
 \qquad V_j=\bigotimes_{z\in\Lambda_j} V_{j,z}.                     \tag{1}
$$

Here $V_{j,z}$ is an isometry from the old spin and an auxiliary factor at $z$ into its own $b\times b$ block. Extra unused dimensions are allowed. The auxiliary vector is pure and otherwise unrestricted. Neither the isometries nor the vector need repeat with scale. Equivalently, applying the inverse on the image decodes the entire old code and leaves a **fixed** residual state independent of the encoded vector. The rank $q$ is automatically constant.

The [tensor and boundary supplement](scope.md) relates this hypothesis to [Cirac et al., Fig. 13](https://arxiv.org/abs/2011.12127). It shows how a one-vector identity suffices with local sector control. It also gives an independent theorem for exact MPDOs representing the **actual rectangular Schmidt spectra**, and a shallow-circuit counterexample to inferring (6) from a general refinement circuit.

Then on every sufficiently large torus in the tower there is a family of mutually commuting orthogonal projections of uniformly bounded diameter and density whose common fixed space is exactly $\operatorname{im}P_j$. One can use a finite menu of local matrices at all these sizes. The sum of their complements has gap at least one above its kernel. Linear interpolation from the original Hamiltonian gives a uniformly gapped path, with exactly the same ground space throughout. If the local states converge, the same local construction works at all large sizes, with the usual adjustments of cell widths at a periodic seam.

This excludes intrinsic chirality **in the sense of an obstruction to any commuting-projector representative** for this class of interacting fixed points. In the relative thermal Hall framework of [Kapustin and Spodyneiko, Sec. IV.D](https://arxiv.org/abs/1905.06488), the commuting representative has identically zero microscopic energy currents. Interpreting the phase statement as vanishing chiral central charge uses the corresponding hypotheses on phase invariance and the bulk-edge identification. The theorem does not classify all commuting phases as string nets. It does not cover arbitrary finite-depth disentanglers across block boundaries, or arbitrary finite-bond PEPS.

### Proof in three moves

1. **Count entropy twice.** Subtract the cost of straight cuts from the entropy of a rectangle. In a disjoint-block refinement this remainder adds across the two inputs. Strong subadditivity on a grid shows that the discarded state cannot increase the remainder appreciably. Concavity bounds it in the other direction when the rectangle grows. In every local limit the remainder is constant, giving exact Markov identities on aligned rectangles.
2. **Eliminate diagonal conflicts.** The support projections of aligned overlapping rectangles multiply to the support of their union. Diagonal overlaps can fail to commute. Enforce short checks within horizontal bands first, then compress each crossing check by the nearby band checks. A single multiplication identity works in two orientations and makes all these local compressions commute.
3. **Return to the finite torus.** A limiting support can miss tiny finite-size eigenvalues. Use a local lemma in operator order. Each new check fails with small probability throughout the old code. Exact separation makes this enough to rule out any loss of the code, even without a volume-dependent rate of convergence.

## 1. What the gap gives

For any one level put $P=P_j$. Uniformly over the tower there is a fixed distance $r$ such that
$$
       P X(1-P)Y P=0 \quad \text{if }d(\operatorname{supp}X,\operatorname{supp}Y)>r.        \tag{2}
$$
Supports can be disconnected, macroscopic or winding. Replacing the full projection by a chosen vector would be wrong in general.

Here are details for frustration-free parents. Replace the terms by projections onto their supports. The new sum dominates a fixed positive multiple of the original sum and has the same kernel. Let $\gamma>0$ bound its gap from below, $R$ bound the check diameters, and $g$ bound the degree of the overlap graph. For unit-norm $X,Y$, the norm of the left side of (2) is at most
$$
 \left(1+\frac{\gamma}{(g+1)^2}\right)^{-m/2}
 \quad\text{at distances greater than }2R(g+1)m .
$$
Indeed color the checks in at most $g+1$ disjoint layers. Sweep with the complementary projections, then reverse the sweep, to obtain $D$. The [detectability lemma](https://arxiv.org/abs/1602.01210) bounds the norm on the orthogonal complement by the stated single-round factor. For the moment identity in $P X D^m Y P$, drop any check outside the evolving support of $Y$ against the ground vector on the right. The retained product misses $X$, so it moves left and drops against the other ground vector. Thus $P X D^m Y P=P X Y P$. Subtract $P X P Y P$ and use $D P=P$. The underlying method is standard, see also [Gosset and Huang](https://arxiv.org/abs/1509.06360). The degeneracy and arbitrary-support version is proved in [GraphSweeps.lean](../../../TNLean/PEPS/ParentHamiltonian/Gap/GraphSweeps.lean).

An operator on old spins lifts by adjoining the identity on their auxiliary factors and conjugating by just their block isometries. This preserves its norm and intertwines its action through the encoding of the entire input space with the auxiliary vector fixed. It works for adjoints as well. The fine ground projector intertwines the encoding with $P$, by (1). Hence the matrix elements in (2) are preserved. A full column or row of space between supports grows under iteration. More generally the distance between the descendants of any two sufficiently separated sets tends to infinity. Taking $m$ arbitrarily large proves (2). By the same lift for auxiliary operators, $|\eta_j\rangle$ has exactly product marginals on well-separated sets. Enlarge $r$ once to work for both inputs.

**More general circuit statement.** The same conclusion (2) holds for a dilating placement of the old sites, an isometric padding that intertwines the old single-site algebras with their placements, and any depth-$D$ nearest-neighbor unitary on the new graph intertwining the two ground projectors after padding. For doubled distances, two cones beyond twice the depth gain at least one unit of separation per step. [ExactRefinement.lean](../../../TNLean/PEPS/ParentHamiltonian/Gap/ExactRefinement.lean) proves this without a rank or translation assumption. Product padding followed by a circuit taking the whole old code onto the new one is sufficient. The entropy argument below uses more information, namely the disjoint encoding in (1).

## 2. Straight cuts and a grid

Write $S(x,y)$ for the entropy of an $x$-column by $y$-row rectangle at side length $N$, including winding cases. We use the translation invariance of these entropies. It holds also for the auxiliary state since
$$
 S_{j+1}(b x,b y)=S_j(x,y)+S_{\eta_j}(x,y).                       \tag{3}
$$
The equality holds for any shape enlarged by whole blocks. Thus no symmetry of the actual isometries is needed.

**Bound the information between far regions.** In $\rho=P/q$ the mutual information of two regions at distance greater than $r$ is at most $\log q$. Indeed their compressed operator spaces commute element by element by (2), applied in both orders. Split the finite code space into the simple blocks of the algebra generated by the first region, $\bigoplus_s L_s\otimes R_s$. The other compressed operators belong to its commutant. In each block the normalized trace of a product factors. By (2) these traces compute the joint state as a mixture of at most $q$ product states with the block label shared. Data processing gives the bound. In the auxiliary state the bound is zero.

Put $m=\lfloor N/2\rfloor$ and define
$$
      a=S(N,m)/N,\qquad c=S(m,N)/N.
$$
These quantities are uniformly bounded, and for fixed $w>r+1$ and all $w\le t\le N-w$,
$$
        S(N,t)=aN+O(1),\qquad S(t,N)=cN+O(1).                    \tag{4}
$$
For the auxiliary state the errors vanish. To verify this, write $C(t)=S(N,t)$. Strong subadditivity for translated strips makes $C$ concave in the integer width. Also $|C(t)-C(N-t)|\le\log q$ by Araki–Lieb. Split the periodic direction into four successive widths $w,m-w,w,N-m-w$. Comparing the complementary opposite pairs by Araki–Lieb and the preceding information bound gives
$$
  2 C(w) \ge C(m-w)+C(N-m-w)-2\log q.
$$
For large $N$, both arguments on the right lie in the half of $[w,m]$ nearer $m$. If $C(m)>C(w)$, concavity therefore gives $C(m)-C(w)\le 2\log q$. The same bound is immediate otherwise. Concavity and the complement bound give $C(t)\ge C(m)-3\log q$ in the full indicated interval. Conversely $C(t)+C(N-t)\le C(m)+C(N-m)$ implies $C(t)\le C(m)+\log q$. Finally $C(w)\le wN\log d$ with $d$ the fixed spin dimension, or a fixed bound on the auxiliary dimension. This proves (4) in both orientations.

Define the remainder
$$
              f(x,y)=S(x,y)-ax-cy .
$$
For all fixed $x,y\ge w$, this is bounded uniformly in $N$. Two inequalities are the essential point.

* **Increasing either side almost increases the remainder.** For fixed $t\ge x$, concavity on $[x,N]$ gives
$$
 S(t,y)-S(x,y)\ge \frac{t-x}{N-x}\,[S(N,y)-S(x,y)]
                \ge a(t-x)-O_{x,y,t}(1/N).
$$
Here the entropy of a fixed rectangle is bounded. The analogous inequality holds vertically.
* **The auxiliary remainder is at most $O_{x,y}(1/N)$.** Take alternating vertical strips of width $x$ and alternating horizontal strips of height $y$. Call the unions of the even strips $U$ and $W$. With exactly $2k$ and $2l$ strips respectively, $U\cap W$ and $U^c\cap W^c$ each consist of $kl$ well-separated rectangles. Their entropies add by exact product structure, including for unions of many pieces. Purity and strong subadditivity give
$$
  2kl S_\eta(x,y)=S_\eta(U\cap W)+S_\eta(U\cup W)
       \le S_\eta(U)+S_\eta(W)=k c_\eta N+l a_\eta N.
$$
When the lengths divide, $N=2kx=2ly$ and the claim follows exactly. Otherwise take $k=\lfloor N/(2x)\rfloor$, $l=\lfloor N/(2y)\rfloor$ and enlarge the last strip in each orientation by the remainder. At most $O(k+l)$ rectangles change, with bounded entropies. The strip entropies on the right are unchanged by (4). Dividing by $2kl$ gives the claim.

Equation (3) on winding strips and (4) give $b a_{j+1}=a_j+a_{\eta_j}+O(1/N_j)$ and likewise for $c$. Consequently
$$
 f_{j+1}(x,y)\le f_{j+1}(bx,by)+O(1/N_j)
        \le f_j(x,y)+O(1/N_j).                                  \tag{5}
$$
All constants here may depend on the fixed rectangle. The errors are summable because the tori grow geometrically. A bounded-below sequence obeying the last inequality converges, as seen by adding the remaining error tail. Write the limit as $f_\infty$. The two inequalities in (5) now give $f_\infty(bx,by)=f_\infty(x,y)$. The first inequality above makes $f_\infty$ nondecreasing in each side. By dilating any rectangle until it dominates any other, $f_\infty$ is constant on $x,y\ge w$.

It follows that in **every** subsequential local limit the entropy of a rectangle of these sizes has the form $a_* x+c_* y+\text{constant}$. Pass to a further subsequence for the two bounded slopes if necessary. Local entropy is continuous in fixed dimension. Hence for any three aligned consecutive rectangles $A,B,C$ of common height, with that height and the middle width at least $w$,
$$
  I(A:C\mid B)=S(AB)+S(BC)-S(B)-S(ABC)=0.                       \tag{6}
$$
The rotated assertion holds too. We have used no entropy postulate for regions with corners cut out or holes.

## 3. From aligned rectangles to *local* commuting checks

Here is a separate statement. On the plane take consistent local marginals satisfying (6) in both directions. Suppose every local term of a given frustration-free parent annihilates the appropriate marginal. We construct bounded rectangles and local commuting checks which enforce all these terms. The construction depends on only finitely many marginals. For use on large periodic lattices they should be translation invariant, as they are here.

Let $p_Z$ denote the orthogonal projection onto the reduced support on $Z$, extended by the identity elsewhere. By the [Hayden–Jozsa–Petz–Winter theorem](https://arxiv.org/abs/quant-ph/0304007), (6) gives
$$
              p_{AB}p_{BC}=p_{BC}p_{AB}=p_{ABC}.                \tag{7}
$$
Indeed on the support of $B$ the state splits into a direct sum of products on $A B_L$ and $B_R C$. In each summand the two marginal supports impose the two corresponding support conditions on disjoint factors. Both projections vanish off the support of $B$. We will only multiply supports by (7) for **aligned** overlaps.

**A warning that matters here.** Overlapping rectangles offset in both directions can have noncommuting projections. As a hand check, put a copy of the four-qubit single-excitation state $(|1000\rangle+|0100\rangle+|0010\rangle+|0001\rangle)/2$ on the corners of every plaquette, using independent qubits in a spin. Rectangle entropies are affine in the side lengths, by counting the plaquettes cut on sides and corners. An adjacent pair of qubits in one copy has support spanned by $|00\rangle$ and $|01\rangle+|10\rangle$. Projections for two such pairs meeting on one qubit fail to commute, already on $|100\rangle$. At the crossing of two offset rectangle boundaries these two restrictions occur. The following construction works even in this situation.

**Choose the regions.** Partition the torus into columns and horizontal rows of width and height between $s$ and $2s$, where $s$ exceeds both $w$ and the check diameters. Use an even number of columns, indexed cyclically, and group each three consecutive rows into a band. This is possible on all large tori by distributing remainders. On each band use the support checks on every consecutive **pair** of columns over its entire height. Call them the band checks. They commute by disjointness or (7). Their product over a consecutive run of pairs is the support of its rectangular union.

At each boundary between two bands use the three-column windows $I_j=[2j,2j+2]$ with both endpoints included. Let $A_j$ be the support on the full two bands over $I_j$, and let $E_j$ be the product of all band checks in these bands whose column pair meets $I_j$. Indices here include the choice of boundary. Thus $E_j$ uses at most five columns in each of the two bands. Define
$$
                  T_j=E_j A_j E_j,\qquad F_j=\mathbf 1_{\{1\}}(T_j).           \tag{8}
$$
The final checks are $F_j$. They are local orthogonal projections. The elementary equality case of contractivity of two projections gives
$$
        F_j v=v\quad\Longleftrightarrow\quad E_jv=A_jv=v.
$$
They act as identity on the limiting local state. Passing all of them forces the original checks since every original term fits in some full two-band window and annihilates its support. All assertions about local intersections apply also across periodic seams, by translating their bounded unions into the plane.

**One multiplication identity.** A band check commutes with $T_j$ because it is included in $E_j$ or disjoint from $A_j$, and commutes with all band checks. For any two indices put $Q=E_i E_j$. Each product $T_i T_j$ and $T_j T_i$ is supported in $Q$ on the left and right, and $Q$ commutes with both compressions. It suffices to commute $Q A_i Q$ and $Q A_j Q$. If $X,Y$ represent them on $Q$, meaning $QXQ=Q A_i Q$ and $QYQ=Q A_j Q$, it is enough that
$$
      [X,Y]=0,\qquad Q=LR,\qquad [L,R]=[X,L]=[Y,R]=0
$$
with $L,R$ projections. Indeed
$$
       QXQYQ=QXLR YQ=QLXYRQ=QXYQ .
$$
Reverse the order for the other product. We give both splittings explicitly.

* **Same boundary.** Use $X=A_i,Y=A_j$. The windows are aligned and either overlap by a full column or are separated by at least one unused column, hence commute. Each two-column band check in $Q$ commutes with at least one of $X,Y$. It either misses one window or lies inside one, in which case that window's support enforces it. Indeed for the neighboring windows $[0,2]$ and $[2,4]$ a consecutive pair meeting both must lie in one. Assign each check to a side with which it commutes, giving $L,R$ as products.
* **Neighboring boundaries.** Replace the full crossing rectangles by just their facing rows, the last row of one band and first of the next over the same columns. These narrower supports represent the same compressions. By (7) the full support is the product of the two single-band supports over the window and the narrow crossing support. The single-band supports are enforced by $Q$. The two narrowed rectangles are disjoint. In the shared band, the column-pair checks in $Q$ give products over consecutive runs. Replace each run by its whole rectangular support, then split that support using (7) into the upper two rows and the lower two rows of the band. They overlap in the middle row. The upper support misses the lower crossing and the lower support misses the upper crossing. The checks on either outer band miss the opposite crossing. This gives commuting $L,R$ as required.

Nonneighboring boundaries have disjoint bands. Thus the $T_j$ commute pairwise, and so do their spectral projections $F_j$. The precise algebra of (8), the intersection calculation, the multiplication identity and passage to the spectral projections are in [RectangularSupports.lean](../../../TNLean/PEPS/ParentHamiltonian/Gap/RectangularSupports.lean).

## 4. Why no finite-size sector is lost

Choose a local limit as above, and write $Q(S)=\prod_{i\in S}F_i$. On a sufficiently large finite torus $Q(\mathrm{all})\le P$ because the limiting local marginals obey the same fixed original terms. The reverse inclusion needs a proof. It would be unsafe to assume convergence of support projections or sum small one-site errors over the volume.

Let $N_i$ consist of the checks within distance $r$ of $F_i$, including itself, with $|N_i|\le D$ uniformly. If for every $i$
$$
               P(1-F_i)P\le 2^{-D-1}P,                           \tag{9}
$$
then $Q(\mathrm{all})=P$. To see this put $p(S)=P Q(S)P$. For $U=S\setminus N_i$ we have
$$
  0\le p(S)-p(S\cup\{i\})\le P(1-F_i)Q(U)P
      =P(1-F_i)P\,p(U)\le 2^{-D-1}p(U).
$$
The equality uses (2) for the entire far set. Reversing the order gives the same product, so the last inequality is valid in operator order. Induct on $|S|$ to show $p(S)\le 2p(S\cup\{i\})$. Insert the at most $D$ omitted indices one at a time. The induction hypothesis gives $p(U)\le 2^D p(S)$, with the empty insertion immediate. The displayed bound now gives the induction step. Thus $P\le 2^{|S|}p(S)$. For the full set, $Q(\mathrm{all})\le P$, so the difference projection $P-Q(\mathrm{all})$ must vanish. This adaptation of the elementary local lemma is formalized in [LocalExclusion.lean](../../../TNLean/PEPS/ParentHamiltonian/Gap/LocalExclusion.lean).

Finally (9) is available at every sufficiently large size. Work in the compact space of density matrices on one fixed box containing every translated check type. A subsequential limit extends, by further diagonal extraction, to consistent limiting marginals at all fixed scales. Use its construction from Section 3. Each $1-F_i$ has zero expectation at this limit. A trace-norm error less than $2^{-D-1}/q$ suffices since for positive $B$,
$$
                    \|P B P\|\le\operatorname{Tr}(PB)=q\operatorname{Tr}(\rho B).
$$
The box and the bound $D$ are independent of the chosen limit. Finitely many of these neighborhoods cover the compact set of limit points, and all sufficiently late box marginals lie in their union. This proves the finite-menu assertion and finishes the proof. For the gap along the path, both positive endpoints dominate their respective gaps times the **same** complement $1-P$. No stability theorem for perturbations is needed.

## What is new and what is outside the theorem?

The proposed new combination is the crossed-strip entropy estimate for an arbitrary discarded state, the two splittings in (8) using only aligned rectangular identities, and the operator local lemma returning to the exact finite-volume code. The proof does not need a uniform lower bound on a nonzero eigenvalue of a reduced density matrix. It uses the **fixed** microscopic parent when transporting local annihilation relations to a limit and back. Neither completeness of the phase classification nor priority for any individual lemma is claimed.

* [Kim, Lin, Ranard and Shi](https://arxiv.org/abs/2404.05867) construct commuting parents from entanglement bootstrap axioms A0 and A1 using an overlapping cover. Their setting also yields a local uniqueness property. Here the only entropy identities used to make the checks are for triples of aligned rectangles, and they are derived from (1) and the gap. [Kim](https://arxiv.org/abs/2010.07424) studies the distinct marginal-extension problem for entropy scaling. [Li et al.](https://arxiv.org/abs/2408.10306) analyze modular and charge estimators under an exact entanglement condition. We do not infer conditional independence just from decay of unconditioned correlations.
* The [quantum local lemma of Ambainis, Kempe and Sattath](https://arxiv.org/abs/0911.1696) concerns subspaces with a relative-dimension notion of independence. Here the decisive quantity is a lower bound on the success operator on **every vector** of an arbitrary original code. It is enough for equality because the new common space is already contained in that code.
* [Pérez-García et al.](https://arxiv.org/abs/0707.2260) prove uniqueness for injective PEPS parents. [Schuch, Pérez-García and Cirac](https://arxiv.org/abs/1010.3732) discuss the isometric and perturbative regimes. Nothing in the proof above assumes normality or uniqueness. Conversely those hypotheses by themselves do not supply (1). [The companion argument](filtered.md) treats normal PEPS and invertible circuit images of suitable commuting codes using the weaker **overlapping circuit** version of physical refinement.
* [Dubail and Read](https://arxiv.org/abs/1307.7726) and [Li and Mong](https://arxiv.org/abs/1703.00464) concern free-fermion obstructions. The [Bachmann–Du–Fraas preprint](https://arxiv.org/abs/2610.21172) also concerns translation-invariant free fermions. [Fan et al., no-go theorem 2](https://arxiv.org/abs/2511.19612) consider sequential preparation with two-local gates, an MPS resource and a specified cylinder geometry. [Chu, Zhu and Gorshkov](https://arxiv.org/abs/2304.13748) interleave strictly local layers with continuous quasi-local evolution in MERAQLE. Its tails prevent the strict support argument in Section 1. Neither a chiral entanglement spectrum nor a gap above a variational sector is a certificate of the required parent gap.
* Length-dependent one-dimensional MPDO fusion coefficients, a finite-group or coalgebra symmetry of a double-layer boundary, and a proposed modular datum such as those of [Ng, Rowell and Wen](https://arxiv.org/abs/2308.09670) do not implement (1). This theorem makes no inference from such data alone. The [separate charge calculation](Hall.md) treats physical seam fluxes. Charge curvature is not a detector of neutral chirality.

**Remaining obstruction.** In an arbitrary finite-propagation refinement the disentanglers can cross block boundaries. They preserve (2), but (3) does not follow. A winding-strip support may then require operations all the way around the torus. A general PEPS need not admit even the physical lift leading to (2). No conclusion about the unconditional chiral PEPS conjecture follows.

**Verification.** The companion [diagnostic](check.py) checks the finite cover geometry and the single-excitation example. The cited Lean modules check separate implications. No end-to-end Lean verification of the entropy limit, the equality case of strong subadditivity applied here or the full lattice construction is claimed.
