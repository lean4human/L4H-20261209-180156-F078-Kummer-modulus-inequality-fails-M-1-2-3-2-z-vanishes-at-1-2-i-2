# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kummer modulus inequality fails: M(1/2,−3/2,z) vanishes at 1/2+i√2/2

## Original statement

    Let $M(a,b,z)=\sum_{n\ge0}(a)_nz^n/((b)_n\,n!)$ with $(x)_n=x(x+1)\cdots(x+n-1)$ and $b\notin\{0,-1,-2,\dots\}$. For $a=1/2$, $d=2$ (so $b=a-d=-3/2$, admissible) and $z_0=1/2+i\sqrt2/2$, the inequality $|M(a,a-d,z_0)|\ge M(a,a-d,\operatorname{Re}z_0)$ fails: the left side is $0$ and the right side is $\tfrac23e^{1/2}$.

## Source or original work

    Mathesis: ggps2025, version 1.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23920556-counterexamples-to-conjecture-25-and-remark-6-of-garrappa-gerhold-popolizio/blob/7dbed22c1330e5ebebeea2bad299d025eeffc6f0/versions/v1/manuscript/note.tex
    Statement location: quote_1: bytes 10174..10276 sha256 d62cf1b1883f235df9dec875c56bd73d0a89cb1373f06cbd8a24913e2ab26ebd; quote_2: bytes 2740..2793 sha256 069384de35f8777570521c5a854bd91b4dfcf57d4cb5b2a9f970cf4e7c0b8330; quote_3: bytes 2809..2929 sha256 91d7f058e7aa41c7bf364d56850c616f8206d77f2efa330a452bd592d88c7376
    Mathesis target: mathesis-papers/10.5281-zenodo.23920556-counterexamples-to-conjecture-25-and-remark-6-of-garrappa-gerhold-popolizio/direct-4520cebc1d632f6bbc48b141
    Source SHA-256: 598eac8bfa94b5f964f6497b06e1cce74d575736d32be5101493d22ec18ea21c
    Target SHA-256: f743e683e3e5216dbb83f6c4c8ac41308b9211312c8ca01e1866e1fc2ce8f846
    Public package SHA-256: 3452570e56fabd532184c8863edbf4c484a1c6f2d76b6bf15388c3696771c45d

## Definitions and assumptions

    definitions: Kummer function $M(a,b,z)=\sum_{n\ge0}(a)_nz^n/((b)_nn!)$ with rising factorial $(x)_n=x(x+1)\cdots(x+n-1)$, defined for $b\notin\{0,-1,-2,\dots\}$.
    
    domains: $a=1/2$, $d=2$, $b=a-d=-3/2$, $z_0=1/2+i\sqrt2/2\in\mathbb C$.
    
    quantifiers: None free; the statement asserts failure of $|M(a,a-d,z)|\ge M(a,a-d,\operatorname{Re}z)$ at the specific $(a,d,z_0)$.
    
    assumptions: $a,d>0$ and $a-d$ not a nonpositive integer (both hold: $a=1/2$, $d=2$, $a-d=-3/2$).
    
    boundaries: Strict failure (the inequality $\ge$ is false).
    
    nonvacuity: The admissibility condition $b=-3/2\notin\{0,-1,-2,\dots\}$ is included in the Lean statement as a conjunct and holds; the source checks it explicitly.
    
    prerequisites: Pochhammer cancellation $(1/2)_n/(-3/2)_n=1-\tfrac43n+\tfrac43n(n-1)$, giving $M(1/2,-3/2,z)=e^z(1-\tfrac43z+\tfrac43z^2)$.
