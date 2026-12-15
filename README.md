# Reducing stable ternary sorting to balanced words

## Original statement

Let $f$ keep all zeros and ones in their original relative order and move all twos to the end. Suppose there is a constant $c$ such that for every $N=2^k$ with $k\ge 0$, a circuit of size at most $cN$ computes $f$ on all words of length $N$ with exactly $N/2$ twos. Then there is a constant $C$ such that for every $n\ge 0$, a circuit of size at most $Cn$ computes $f$ on all ternary words of length $n$.

## Source or original work

Kenneth W. Regan states this restriction on Open Problem Garden and gives a counting reduction in Theorem Three of his essay.

## Definitions and assumptions

At each length a fixed circuit has ternary inputs and one output wire per position. A gate applies any binary operation on trits to two input or earlier gate wires. A missing wire supplies zero. Wires can be used repeatedly. Size counts gates.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Linear-size circuits for stable ternary sorting?

https://web.archive.org/web/20250125092255id_/http://www.openproblemgarden.org/op/linear_size_circuits_for_stable_0_1_2_sorting

File SHA-256: 8ce5e83ecbde882ba832882fa55fe1ba32b72b956a5e7285a527c4f2cdc0bb6f

Open Problem Garden, node 474, Discussion, power of two restriction

It suffices to compute $ f(x) $ when $ |x| $ is a power of $ 2 $ and exactly half the entries are $ 2 $.
