# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Reducing stable ternary sorting to balanced words

## Original statement

    Let $f$ keep all zeros and ones in their original relative order and move all twos to the end. Suppose there is a constant $c$ such that for every $N=2^k$ with $k\ge 0$, a circuit of size at most $cN$ computes $f$ on all words of length $N$ with exactly $N/2$ twos. Then there is a constant $C$ such that for every $n\ge 0$, a circuit of size at most $Cn$ computes $f$ on all ternary words of length $n$.

## Source or original work

    Kenneth W. Regan states this restriction on Open Problem Garden and gives a counting reduction in Theorem Three of his essay.

## Definitions and assumptions

    At each length a fixed circuit has ternary inputs and one output wire per position. A gate applies any binary operation on trits to two input or earlier gate wires. A missing wire supplies zero. Wires can be used repeatedly. Size counts gates.
