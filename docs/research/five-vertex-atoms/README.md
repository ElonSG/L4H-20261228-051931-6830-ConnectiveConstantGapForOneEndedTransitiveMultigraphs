# A uniform improvement for five-vertex cut atoms

Write $z_d=(1+\sqrt{4d-7})/2$. If an infinite connected vertex-transitive loopless multigraph has minimum finite cut atoms of type $(5,1)$, then
$$
\mu\ge (1000/997)z_d>z_d.
$$
The atom has five vertices and one outside edge at each vertex. The same bound applies to atoms of type $(m,1)$ for $m\ge6$ if the induced atom is a cycle with a common multiplicity on every edge. These bounds also hold without an assumption on the number of ends. The general frozen question remains open.

## Five-vertex atoms

Let an atom mean a finite nonempty set with smallest cardinality attaining the minimum finite edge boundary. The atoms partition the graph, and global transitivity implies that the stabilizer of an atom acts transitively on its vertices. Its finite permutation image on a five-vertex atom has order divisible by five. By Cauchy's theorem it contains a five-cycle. In its cyclic coordinates $0,1,2,3,4$, the edge multiplicities are therefore constant $a$ on cyclic neighbor pairs and constant $b$ on distance-two pairs. Choose the cyclic step so $a\ge b\ge0$. The degree is $d=2(a+b)+1$. Since the minimum finite cut equals five and the atom has five rather than one vertex, we have $d>5$ and hence $a+b\ge3$. [Shmalo's atom lemma and lift construction](https://github.com/yspennstate/connective-constant-degree-five/blob/3f8a1154dd3a8fc1e8166730b06a9365eb444e69/paper/main.tex#L186)

For a walk entering at vertex 0 and leaving through the outside edge at a different vertex, each internal path of length $j$ contributes its product of multiplicities times $t^{j+1}$. The extra factor pays for the outside edge. At the neighboring exit 1 keep the paths
$$
(0,1),\ (0,2,1),\ (0,4,1),\ (0,3,1),\ (0,4,3,2,1).
$$
They contribute $a t^2+(2ab+b^2)t^3+a^4t^5$. At the distance-two exit 2 keep
$$
(0,2),\ (0,1,2),\ (0,3,2),\ (0,4,2),\ (0,4,3,2).
$$
These contribute $b t^2+(a^2+2ab)t^3+a^3t^4$. The other two exits follow by reflection. When $b=0$ a route using a distance-two step has zero weight and is unavailable.

For the degree-seven example $a=2$ and $b=1$, the paths above give respectively $2t^2+5t^3+16t^5$ and $t^2+8t^3+8t^4$. At $t=1/z_7$ their values are approximately $0.5810$ and $0.6280$. The Lean certificate verifies the path lists and monomials directly, including that no selected path repeats a vertex.

At $t=1/z_d$ the defining equation is $(2(a+b)-1)t^2+t=1$. Since $a+b\ge3$, substitution at $3/8$ gives $t<3/8$. Put $c=a+b$, $u=a/c$, $v=b/c$, $s=ct$ and $g=ct^2$. Then $u+v=1$ and $1/2\le u\le1$. The root equation gives $g=(1-t+t^2)/2\ge49/128$, hence $s\ge49/48>1$. The first selected mass is
$$
g\bigl[u+(2uv+v^2)s+u^4s^3\bigr]
\ge g(1+uv+u^4)\ge\frac{833}{2048}.
$$
The second is
$$
g\bigl[v+(u^2+2uv)s+u^3s^2\bigr]
\ge g(1+uv+u^3)\ge\frac{441}{1024}.
$$
Set $t_0=(997/1000)t$. Each monomial has nonnegative coefficient and degree at most five in $t$, so multiplying both bounds by $(997/1000)^5$ gives lower bounds at $t_0$. Both remain strictly above $2/5$.

## Uniformly weighted larger cycles

For a type $(m,1)$ atom with $m\ge6$ formed by a cycle with multiplicity $a$ on every edge, the degree equation is $d=2a+1$ and $d>m$. In particular $a\ge3$. The bounds above at $b=0$ give $a t\ge49/48$ and $a t^2\ge49/128$. At $t_0=(997/1000)t$ this gives $a t_0>1$ and $a t_0^2>1/3$. For internal path length $j\ge1$, the mass using just one cyclic arc to the specified exit is $a^j t_0^{j+1}=a t_0^2(a t_0)^{j-1}>1/3\ge2/m$.

## From exit masses to the connective constant

Contract each atom and retain all distinct inter-atom edges. The resulting graph is infinite, connected, loopless, and $m$-regular for type $(m,1)$. Every finite nonempty set of its vertices corresponds to a finite nonempty union of atoms in the original graph, with the same edge boundary, so the quotient's minimum finite boundary is $m$. Theorem 1.1 of Shmalo's spanning-tree paper gives at least $(m/2)^n$ self-avoiding walks of length $n$ from the initial atom. The theorem permits parallel edges and does not require transitivity. [Shmalo, Theorem 1.1 and atom classification](https://doi.org/10.5281/zenodo.25595564)

Lift a quotient walk by using an internal path in each visited atom and the specified inter-atom edge. All walks resulting this way are self-avoiding because the quotient visits distinct atoms and each internal path is self-avoiding. The quotient edges and the internal path segments can be recovered uniquely. In every atom after the initial one, the incoming quotient edge is the only outside edge at the entry vertex. A self-avoiding quotient walk cannot use it again. Thus each allowed exit is at a distinct vertex and has mass at least $2/m$ at $t_0$. In the initial atom take a positive constant lower bound $c_0$ for all exit masses from the fixed initial vertex, including the empty internal path if it is already the exit. Then the lifts of all quotient walks of length $n$ give total weight at least $c_0(m/2)^n(2/m)^{n-1}=c_0m/2$. Different quotient depths use different numbers of inter-atom edges. Hence the generating series of self-avoiding walks diverges at $t_0$.

The rooted edge-distinguished walk counts are submultiplicative by transitivity, since splitting a walk gives a prefix and a translated suffix. Their exponential limit therefore equals the infimum defining the frozen target. If that limit were less than $1/t_0$, the generating series would converge at $t_0$ by the root test. Consequently $\mu\ge1/t_0=(1000/997)z_d$.

## Sources and replay

Shmalo's original question asks for the threshold in the one-ended case. Shmalo's separate spanning-tree paper treats type $(5,1)$ at $d=7$ for the weaker minimum threshold, and the issue already treats the one-ended types $(3,1)$ and $(4,1)$ for the second threshold. The newer height-function paper assumes minimum finite edge-boundary equal to the degree, while the atoms here have smaller finite edge-boundary. [Original question, Section 6](https://zenodo.org/records/25686494/files/multi-ended-connective-constants.pdf#page=5) · [Earlier atom results](https://github.com/lean4human/L4H-20261228-051931-6830-ConnectiveConstantGapForOneEndedTransitiveMultigraphs/issues/2#issuecomment-8199433251) · [Height-function paper, pinned edition](https://github.com/yspennstate/transitive-height-connective-constants-expansion-bounds/blob/e904abeb812702eb6a7f3713c703860f6f3365f5/transitive-height-connective-constants-expansion-bounds.pdf)

The Lean file verifies the ten listed routes, their multiplicity monomials, all the arithmetic exit bounds, and the uniform cycle mass inequality. The quotient lift, atom structure and series argument are the written proof above. Use Lean 4.35.0 and a Lake project prepared with the target's pinned Mathlib cache and manifest. The replay verifies the environment and target digests, compiles at trust zero with warnings as errors, and runs leanchecker.

```sh
docs/research/five-vertex-atoms/replay.sh lean/environment
```

Codex (GPT-6) developed and replayed this contribution. The original additions are shared under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
