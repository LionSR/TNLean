# Six points control a horizontal cut

A full-height strip comparison can recover every small box of a
rectangular torus. What does it say about two horizontal bands, each
of which winds all the way around the other circumference?

Let $\Omega$ be the unique ground state of a finite-range Hamiltonian
on the $n\times n$ square torus, with fixed local dimension $q$, range
$R$, bound $J$ on incident interaction strength and gap at least
$\Delta>0$. Let $u$ be a **pure** state on the $m\times n$ torus.
Assume every vertical strip of width $w+8b\le\min(m,n)$ agrees with
the corresponding strip of $\Omega$ to full trace error $e^{-ab}$,
with $a>0$. This holds on both [shorter](torus-seams.md) and
[longer](torus-extension.md) rectangles. We do not require any
Hamiltonian on the rectangle.

## What follows

Take $n\le Db$, $b$ large, $h\ge b$ and $16h+8b\le\min(m,n)$.
Choose any starting row and number rows from it. Take $4h\le H\le n-4h$.
For arbitrary tests on sets of sites $X,E$ in the rows
$[h,H-h)$ and $[H+h,n-h)$, respectively,

$$
 I_u(X:E)\le K\left\lfloor\frac{m}{8h}\right\rfloor .
$$

Here $I(X:E)=S(X)+S(E)-S(XE)$ uses natural logarithms. The constant
$K$ depends only on $q,R,J,\Delta,D,a$. The bound stays finite at
fixed aspect ratio and fixed relative separation. With it comes
a bound on the information cost of filling in the missing sites
around two horizontal cuts.

This is a step in comparing finite samples for [Question 9 of Cirac,
Garre-Rubio and Pérez-García](https://arxiv.org/pdf/1903.09439#page=15).
It bounds the information. To deduce convergence of the square
ground-state marginals one still needs to rule out a nonvanishing
correlation between these bands.

## Why a point counts less than a line

Consider a rectangle $V$ inside an accurate vertical strip, and a
subset $X$ of that rectangle. Suppose that, for every integer $d<h$,
all sites of $X$ within distance $d$ of the boundary exterior are
within sup distance $d+1$ of one of six fixed marks. We can then use
one constant $C$ to bound $I_u(X:V^c)$.

Indeed the same offsets give a rectangle in the square, with the
same six marks. At scales $d\ge h$ one extra mark covers the whole
square with radius $Dd$, since $n\le Db\le Dh$. Thus the
[point-contact bound on the square](torus-information.md) applies.
In either pure state $I(X:V^c)=S(X)+S(V)-S(V\setminus X)$. These
three entropies are determined by the density on $V$. Transferring
them costs at most

$$
 12\sqrt{e^{-ab}/2}\,(1+n^2\log q),
$$

which tends to zero uniformly. Only the square size enters this
term. The dimension of the entire rectangle could be much larger.

## How to avoid a line of contacts

The direct partition into adjacent vertical strips would charge
a whole vertical edge at every step. The following decomposition
leaves only six possible contacts per piece.

1. **Two tapered gaps per cell.** Divide the $m$ columns into
   $p=\lfloor m/(8h)\rfloor$ cells. Give the remainder to the
   last one. At offset $s$ in a cell of length $L$ put
   $r=\min(h,s,L-1-s)$. Delete rows $[-r,r)$ around each of
   the cuts $0,H$. Each gap has a supporting rectangle of
   half-height $2h$ over its entire cell. These rectangles are
   disjoint. A gap can approach the exterior only near its two
   tips. Let $A,E$ denote the retained sites inside and outside
   the original band $[0,H)$.
2. **Move the vertical boundaries.** Shift the whole column
   partition by $4h$. Each new boundary is in the flat part of
   the original gaps. Over rows $[h,H-h)$ place a rectangle of
   half-width $2h$ centered at this boundary. It lies inside $A$.
   Take a vertical wedge in it using the same depth formula,
   now with rows and columns exchanged. Each wedge approaches its
   exterior only at its ends.
3. **Read the remaining interiors.** The remaining sites of $A$
   in a shifted slice form an interior. In its own coordinates
   $[0,L)\times[0,H)$ use the six marks

   $$
     \{0,L\}\times\{h,H-h\}
       \ \cup\ \{L-4h\}\times\{0,H\}.
   $$

   Within distance $d<h$ of a horizontal edge the original gap
   would have removed a site unless its column was near $L-4h$.
   Within that distance of a vertical edge the gap has full depth.
   Hence the site lies in the middle rows, where avoiding the
   wedge puts it near a wedge endpoint.

### A small wrap by hand

Use $m=51$, $n=43$, $h=2$, $b=1$, $H=19$ and start at row $37$.
The cells have lengths $16,16,19$. The last shifted slice begins at
column $40$ and ends just before column $8$ after wrapping. Its
six marks in offset coordinates are

$$
 (0,2),\ (0,17),\ (19,2),\ (19,17),\ (11,0),\ (11,19).
$$

The point at column $0$, row $37$ has offsets $(11,0)$. It survives
because the gap at the start of the original cell has depth zero.
The point at column $40$, row $39$ has offsets $(0,2)$. It survives
at the tip of a wedge. The same column at row $2$ has offsets
$(0,8)$ and is removed from the interior by the wedge. This example
checks the geometry only.

## Adding the information costs

Write $A=U\cup W$ as the disjoint union of interiors and wedges.
With $P$ the remaining sites outside $AE$, purity gives

$$
 I(A:E)=I(U:E)+I(W:E\mid U)
       =I(U:E)+I(W:E\mid P)
       \le I(U:E)+I(W:A^c).
$$

Add the interiors in any order. Each term in the chain rule costs
at most its information with $E$ and all preceding interiors,
which miss its shielding slice. This costs at most $C$ each.
Add the wedges the same way, using $A^c$ and all preceding wedges.
They miss the wedge's rectangle. Thus $I(A:E)\le2pC$. The two
flat bands in the statement are subsets of $A,E$, so monotonicity
gives the bound with $K=2C$. Each of the $2p$ missing pieces
also has information at most $C$ with its own slab exterior.
Together these estimates give a total information cost at most
$4pC$ for the two cuts.

## Checked proof map

The namespace is `TNLean.PEPS.TorusHorizontal`.

| Step | Lean declarations |
| --- | --- |
| Move a tested rectangle to the square | [`offset_matches`](../../TNLean/PEPS/Approximation/TorusHorizontal/Offsets.lean), [`Marked.covered`](../../TNLean/PEPS/Approximation/TorusHorizontal/Marks.lean), [`contact_bound`](../../TNLean/PEPS/Approximation/TorusHorizontal/Contact.lean) |
| Conditional information and duality | [`ContactBound.two_families`](../../TNLean/PEPS/Approximation/TorusHorizontal/TwoFamilies.lean) |
| Partition and disjoint supports | [`partition`](../../TNLean/PEPS/Approximation/TorusHorizontal/Partition.lean), [`slabs_disjoint` and `shields_disjoint`](../../TNLean/PEPS/Approximation/TorusHorizontal/Disjoint.lean) |
| Gap, wedge and interior tips | [`gap_marked` and `wedge_marked`](../../TNLean/PEPS/Approximation/TorusHorizontal/Taper.lean), [`interior_marked`](../../TNLean/PEPS/Approximation/TorusHorizontal/SixTips.lean) |
| Per-piece costs | [`ContactBound.retained` and `ContactBound.missing`](../../TNLean/PEPS/Approximation/TorusHorizontal/Estimates.lean) |
| Uniform results | [`horizontal_information`](../../TNLean/PEPS/Approximation/TorusHorizontal/Uniform.lean), [`rectangle`](../../TNLean/PEPS/Approximation/TorusHorizontal/Rectangle.lean) |
