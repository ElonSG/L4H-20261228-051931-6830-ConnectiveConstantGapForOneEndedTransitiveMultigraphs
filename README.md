# A gap in connective constants of one-ended transitive multigraphs

## Original statement

For every infinite connected one-ended vertex-transitive loopless multigraph of finite degree $d\ge3$, does its connective constant satisfy $\mu\ne\sqrt{d-1}\ \Longrightarrow\ \mu\ge (1+\sqrt{4d-7})/2$?

## Source or original work

Yitzchak Shmalo asks whether the second threshold from his theorem on graphs with multiple ends also applies to graphs with one end. Geoffrey Grimmett and Zhongyang Li posed the earlier minimum question. Shmalo gives partial bounds using spanning trees and separately treats simple cubic graphs.

## Definitions and assumptions

An undirected multigraph is connected and vertex-transitive, with no loops and finite constant degree counted with multiplicity. One end means no finite set of edges separates two infinite parts. From a fixed vertex count the length-$n$ walks visiting no vertex twice, distinguishing parallel edges. Write $C_n$ for this number and $\mu=\lim_{n\to\infty} C_n^{1/n}$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6. Questions 1 and 2 on one-ended multigraphs

https://zenodo.org/records/25686494/files/multi-ended-connective-constants.pdf

Paper 6b31e50005bc58848664e585 / 3 / ends

SHA-256: 6a62d09b83e10037708089a2e203b6970368b4cdfc6815e001d5166777c75d26

Section 6, page 4, item 2 on the second bound for one-ended graphs

Do one-ended graphs other than those with $\mu=\sqrt{d-1}$ satisfy $\mu\ge z$?
