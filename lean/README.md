<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator matched the statements.**

All main results are proved given two cited theorems from the literature. Four of the nine statements are proved directly. Five take one of the two cited theorems as an explicit hypothesis. The two outside theorems are not proved here. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | passed |
| nanoda | A separate kernel checks the exported proofs. | passed |
| Comparator | The eight selected theorems match the separate Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polynomial_hamiltonian_instability/
<!-- LIVE-LINKS-END -->

# An Explicit Polynomial Hamiltonian's Equilibrium Is Unstable Exactly When Rationals Approximate Its Irrational Frequency Ratio Faster Than Every Exponential Rate

Dave Goel

Theorem numbers as in version 1 of the paper.

[Version 1](https://doi.org/10.5281/zenodo.25748217) (December 29, 2026, 10:35 UTC) · [All versions](https://doi.org/10.5281/zenodo.25748216) · [Repository](https://github.com/david44hello/paper_polynomial_hamiltonian_instability)

The [claim map](CLAIM_MAP.tsv) links the paper to the [nine Lean statements](Elliptic/Paper/Statements.lean).

The comparison covers Theorems 1.1 and 1.2 in eight statements. Three give direct constructions, including the rational example. Three add density one of analytic KAM tori given the theorem of Eliasson, Fayad and Krikorian. Two give stability and the arithmetic criterion given Moser’s invariant curve theorem. The library also proves the supporting estimate `uniform_hit` from Section 2.

## What the proof establishes

For the two-degree systems, the signed vector is (a, −1). The rate is the limsup of log(1/dist(qa, ℤ))/q over positive integers q. Density means local Lebesgue density at zero.

**Theorem 1.1(a)–(b).** For each positive irrational a, `arithmetic_criterion` gives the equivalence between instability and infinite rate for both systems. The finite-rate direction and `stable_two` both use [`Return.stability_of_reduction`](Elliptic/Reduction.lean#L61) with Moser's theorem. At infinite rate, `unstable_two` proves instability directly. For each pair of positive radii, a trajectory starts inside the first and passes beyond the second in finite positive time. The initial point may depend on both radii. The density conclusion in `simultaneous_two` uses the theorem of Eliasson, Fayad and Krikorian.

**Theorem 1.1(c).** `unstable_two` proves that the positive irrational parameters of infinite rate form a residual set in (0, ∞) and have Lebesgue measure zero. It also proves residuality within the positive irrationals.

**Theorem 1.1(d).** `unstable_two` proves that both actions are constant along each zero-energy solution of the original system. It gives complete flow for the degree-18 variant for every a > 0, including rational parameters.

**Theorem 1.2(a)–(c).** For every nonresonant mixed-sign vector, `unstable_three` gives the prescribed frequencies, excursions and a nonsingular action Hessian in degrees 12 and 22, with complete flow in degree 22. `rational_realization` proves that the example at Diophantine frequencies (√2, −1, √3) has a nonsingular action Hessian and gives a linear symplectic rescaling to a rational degree-12 polynomial with excursions. The density conclusions in `simultaneous_three` and `simultaneous_rational` use the same cited density theorem as in Theorem 1.1(b).

## What is assumed

- Given the density theorem of Eliasson, Fayad and Krikorian (Theorem 1.4), the unstable examples have density one of analytic KAM tori at the origin.
- Given Moser's invariant curve theorem in the formulation of Legoll, Luskin and Moeckel (Theorem 3.1), the two-degree systems are Lyapunov stable at positive irrational ratios with finite upper exponential approximation rate. This gives the converse and the exact arithmetic criterion.

Both results enter as explicit theorem hypotheses in the special cases stated in [Definitions](Elliptic/Definitions.lean). The [proof guide](WHAT_TO_READ.md) identifies the nine statements, their dependencies and the steps of the proof.

## How to verify

Install Lean with elan, Git and Python 3.11 or later. From this folder, run `lake exe cache get` to fetch the dependencies for Lean and Mathlib v4.37.1. Then run

```sh
scripts/check.sh && lake --no-cache comparator
```

Expect `Elliptic build, source scan and theorem audit passed.` followed by Comparator's `Your solution is okay!` To inspect the theorem types and axiom lists separately, run `lake env lean PrintAxioms.lean`.

The [comparison file](RegistryChallenge.lean) contains eight statements with intentionally open proof bodies. The [solution](RegistrySolution.lean) imports the proofs independently and has no open proof bodies.

Copyright (C) Dave Goel 2026–now. See the repository license.
