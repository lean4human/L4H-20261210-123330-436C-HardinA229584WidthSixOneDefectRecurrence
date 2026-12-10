# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229584 recurrence for width-six one-defect three-color strips

## Original statement

    Prove that the normalized one-defect counts $a(n)$ of the width-six three-color arrays defined below satisfy the empirical recurrence in OEIS A229584 for every integer $n\ge 7$:
    
    $$a(n)=50a(n-1)-805a(n-2)+4662a(n-3)-12150a(n-4)+14580a(n-5)-6561a(n-6).$$
    
    The equality is over $\mathbb{Z}$.

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229584 (entry dated 26 September 2013), NAME, OFFSET, first FORMULA line.

## Definitions and assumptions

    For each positive integer $n$, consider arrays $A:\{0,\ldots,n-1\}\times\{0,\ldots,5\}\to\{0,1,2\}$. The horizontal bonds are $(i,j)$--$(i,j+1)$ for $0\le i<n$ and $0\le j<5$. The antidiagonal bonds are $(i,j+1)$--$(i+1,j)$ for $0\le i<n-1$ and $0\le j<5$. Count each bond once, with no periodic bonds. A mistake is a bond whose two colors agree. Read cells in row-major order, of rank $6i+j$. Each occurrence of a color $c$ must have an earlier occurrence of every color smaller than $c$. Colors need only be introduced in order and some may be absent. Let $a(n)$ count the arrays with this normalization and exactly one mistake.
