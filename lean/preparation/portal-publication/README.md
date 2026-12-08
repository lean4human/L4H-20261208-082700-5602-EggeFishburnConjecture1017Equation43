# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.17, equation (43), on Fishburn permutations avoiding 321 and a five-letter pattern

## Original statement

    A permutation $\pi$ of length $n$ lists the integers $1,\ldots,n$ once each. It contains a classical pattern $\sigma$ if it has a subsequence of the same length and relative order as $\sigma$, and avoids $\sigma$ if it has no such subsequence. The permutation is Fishburn if there are no indices $1\le i<i+1<j\le n$ with $\pi_i=\pi_j+1<\pi_{i+1}$.
    
    Write $F_n(\sigma,\tau)$ for the set of Fishburn permutations of length $n$ that avoid both classical patterns $\sigma$ and $\tau$. Prove that for every integer $n\ge 1$, 
    
    $$
    \lvert F_n(321,14253)\rvert=\lvert F_n(321,21354)\rvert=2^n-\binom{n}{2}-1.
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.17, equation (43), p. 39. Definitions in §1, pp. 1 and 3.

## Definitions and assumptions

    $n\ge 1$ is an integer. Both classes are Fishburn permutations of $\{1,\ldots,n\}$ with classical avoidance of $321$. The additional pattern is $14253$ for the first class and $21354$ for the second.
