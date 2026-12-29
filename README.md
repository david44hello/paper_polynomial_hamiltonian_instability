# An Explicit Polynomial Hamiltonian's Equilibrium Is Unstable Exactly When Rationals Approximate Its Irrational Frequency Ratio Faster Than Every Exponential Rate

Dave Goel

[Version 1](https://doi.org/10.5281/zenodo.25748217) (December 29, 2026, 10:35 UTC) · [All versions](https://doi.org/10.5281/zenodo.25748216) · [Repository](https://github.com/david44hello/paper_polynomial_hamiltonian_instability) · [Blog & proof news](https://mathpreprints.org/u/davegoel/lean/repo/paper_polynomial_hamiltonian_instability/)

The comparison covers Theorems 1.1 and 1.2 in eight statements. Three give direct constructions, including the rational example. Three add density one of analytic KAM tori given the theorem of Eliasson, Fayad and Krikorian. Two give stability and the arithmetic criterion given Moser’s invariant curve theorem. The library also proves the supporting estimate `uniform_hit` from Section 2.

## What is in this repository

Theorem numbers as in version 1 of the paper.

The [proof guide](lean/WHAT_TO_READ.md) follows the two-degree criterion in Theorem 1.1 and the three-degree constructions in Theorem 1.2.

The [Lean proof](lean/README.md) and [claim map](lean/CLAIM_MAP.tsv) cover the polynomial examples, density of analytic invariant tori and the arithmetic criterion. Across the full library, four statements are proved directly. The other five use special cases of the density theorem of Eliasson, Fayad and Krikorian or Moser's invariant curve theorem as explicit hypotheses. These two cited theorems are not proved here.

Copyright (C) Dave Goel 2026–now.
The original Lean work and documentation in this snapshot are licensed under [CC-BY-NC-SA-4.0](LICENSE).
