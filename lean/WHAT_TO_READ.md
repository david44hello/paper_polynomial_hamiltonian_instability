# Proof guide

An Explicit Polynomial Hamiltonian's Equilibrium Is Unstable Exactly When Rationals Approximate Its Irrational Frequency Ratio Faster Than Every Exponential Rate

Dave Goel

[Version 1](https://doi.org/10.5281/zenodo.25748217) (December 29, 2026, 10:35 UTC) · [All versions](https://doi.org/10.5281/zenodo.25748216) · [Repository](https://github.com/david44hello/paper_polynomial_hamiltonian_instability) · [Blog & proof news](https://mathpreprints.org/u/davegoel/lean/repo/paper_polynomial_hamiltonian_instability/)

Theorem numbers as in version 1 of the paper.

The statement file [Elliptic/Paper/Statements.lean](Elliptic/Paper/Statements.lean) is organized by mathematical claim. The [definitions](Elliptic/Definitions.lean) used in the eight selected theorems are included in the independent [comparison file](RegistryChallenge.lean). Use the namespace `Elliptic.Paper` for the nine results in the [claim map](CLAIM_MAP.tsv).

## The statements and their scope

For the two-degree systems, the signed vector is (a, −1). The rate is the limsup of log(1/dist(qa, ℤ))/q over positive integers q. Density means local Lebesgue density at zero.

The coordinates in each plane are position and momentum. The action is half their squared Euclidean radius. The variable `c` in `two a c` and `three a b w c` is a Boolean flag. The value `true` selects the complete-flow variant. In the two-degree case the degrees are 10 and 18. The three-degree versions have degrees 12 and 22 for the prescribed nonresonant mixed-sign frequencies.

`Arc` uses derivatives within a closed interval and the Cartesian Hamiltonian field. `Stable` tests every solution segment in forward time. The final time is arbitrary, so this tests intermediate times too. `CompleteFlow` requires a solution for every real time from each initial condition. The proof gives a new starting point for each pair of radii. It does not claim one orbit goes to infinity. The zero-energy action identity applies to the original degree-ten Hamiltonian. In the complete variant the actions remain constant on the branch where the weighted actions coincide. [ZeroBranch](Elliptic/ZeroBranch.lean) proves invariance and constructs a zero off that branch on the second momentum axis.

`DensityOneAtZero` measures the complement by Lebesgue outer measure on balls in the maximum norm. Fixed inclusions between these balls and Euclidean balls after scaling give the same density-one condition. The definition of KAM stability requires whole tori in each chosen neighborhood.

The comparison covers Theorems 1.1 and 1.2 in eight statements. Three give direct constructions, including the rational example. Three add density one of analytic KAM tori given the theorem of Eliasson, Fayad and Krikorian. Two give stability and the arithmetic criterion given Moser’s invariant curve theorem. The library also proves the supporting estimate `uniform_hit` from Section 2.

### Theorem 1.1

- **(a)** `unstable_two` gives the infinite-rate direction. `stable_two` applies Moser's theorem to finite rate in Section 4. `arithmetic_criterion` combines those directions into the equivalence. The last two statements use one stability argument.
- **(b)** Section 2 gives the excursions in `unstable_two`. Section 3 gives the density conclusion in `simultaneous_two` using Eliasson, Fayad and Krikorian (EFK).
- **(c)** `unstable_two` proves measure zero and residuality in (0, ∞) for the positive irrational parameters of infinite rate. It restricts [`residual_irrational_exceptional`](Elliptic/Ratios.lean#L60-L62) from ℝ to that open half-line and uses [`exceptional_iff_limsup_eq_top`](Elliptic/Approx.lean#L38) on irrationals. It also gives residuality among positive irrationals and density in every interval with positive endpoints.
- **(d)** In `unstable_two` the zero-energy action identities hold without a rate assumption. The separate completeness clause uses [`two_complete`](Elliptic/Complete.lean#L99) for every positive parameter, including rational values.

### Theorem 1.2

- **(a) and (b)** Section 2 constructs both examples. `unstable_three` gives excursions and a nonsingular action Hessian for the prescribed frequencies in degrees 12 and 22, and complete flow in degree 22. `simultaneous_three` adds density one using EFK. Both statements use [`three_joint`](Elliptic/Coexistence.lean#L27) to keep these properties on the same Hamiltonian.
- **(c)** In Section 2 the frequencies are √2, −1 and √3. `rational_realization` proves the Diophantine bound and exhibits the linear symplectic change giving rational coefficients, degree 12 and excursions. It proves nonsingularity of the action Hessian before rescaling using [`three_quarticBNF`](Elliptic/ThreeNormal.lean) and [`hessian_signed`](Elliptic/Hessian.lean#L78) with the identity permutation. `simultaneous_rational` adds density one for the rescaled polynomial using EFK.

The supporting estimate `uniform_hit` gives the first hitting time and the tracking bound for the fixed rectangle in Section 2. The excursion constructions share its drift estimates and use the stopped orbit to reach at least the target action.

The comments above the compared theorems summarize their hypotheses. Other comments in the library, including file introductions, are short descriptions. What is proved is the Lean statement below the comment.

## The two published inputs

The proof declares no new axioms. The following inputs are ordinary arguments to the corresponding theorems.

1. [Eliasson, Fayad and Krikorian, Theorem 1.4, page 4](https://arxiv.org/pdf/1401.5748#page=4) supplies density one of analytic KAM tori for a nonresonant elliptic equilibrium with a nondegenerate formal frequency map. `BNF.External` specializes the theorem to even polynomial Hamiltonians with a full formal normalization given by homogeneous Lie transformations. The representation uses the pullback on Hamiltonians. With the chosen bracket, exponentiating the adjoint of a generator gives the pullback by its negative Hamiltonian flow. The usual identification of these transformations with formally exact changes of variables is part of the interpretation of the input. The construction of the generators, stabilization of each coefficient and the nondegeneracy test are proved here. This input occurs in `simultaneous_two`, `simultaneous_three` and `simultaneous_rational`.
2. [Legoll, Luskin and Moeckel, Theorem 3.1, page 7](https://arxiv.org/pdf/math/0511178v2#page=7) supplies the analytic invariant curve theorem. `Moser.External` uses a fixed positive twist on a width-one annulus and an interior Diophantine rotation. The domain is invariant under real translations of the angle. The angular and radial errors have separate uniform bounds whose sum is small. This input occurs in `stable_two` and `arithmetic_criterion`.

The direct excursion proofs use neither outside theorem. Each of the five conditional statements takes a hypothesis for the entire statement. The three density results combine direct proofs with the corresponding density conclusion. The arithmetic criterion combines the direct instability result with the conditional converse. Read the theorem types alongside the axiom lists to see which input is used.

The published sources are [Eliasson, Fayad and Krikorian (2013)](https://doi.org/10.1134/S1560354713060154) and [Legoll, Luskin and Moeckel (2007)](https://doi.org/10.1007/s00205-006-0029-1). Page references above use the linked arXiv texts. In the latter, the twist is nonzero before equation (3.7). The proof here fixes a positive twist before choosing the smallness threshold.

## Where the arguments are proved

For instability, a near resonance produces many periods of drift in the same direction. The error estimates keep their accumulated effect small enough for an orbit starting near the equilibrium to reach a prescribed larger action. For positive irrational ratios of finite rate, the leading twist coefficient is nonzero for sufficiently small positive actions. Given Moser’s theorem, an iterate of the return map has an invariant graph for every sufficiently small nonzero energy on the chosen annulus. Sampling and control between returns prevent an orbit starting sufficiently close to the equilibrium from escaping. At zero energy, [Barrier](Elliptic/Barrier.lean#L85-L91) uses constancy of the actions on the local branch.

### Arithmetic and the examples

[Approx](Elliptic/Approx.lean) relates the approximation condition to the extended-real limit superior, extracts reduced fractions and proves the small-divisor bound in the opposite case. [Ratios](Elliptic/Ratios.lean) proves residuality and nullity. [Rate](Elliptic/Rate.lean) states these results and interval density directly in terms of the logarithmic rate. The measure argument passes through the null set of Liouville numbers. [Degree](Elliptic/Degree.lean), [Jets](Elliptic/Jets.lean) and [Energy](Elliptic/Energy.lean) verify the polynomial formulas, linearization and conservation laws. [Diophantine](Elliptic/Diophantine.lean) uses four conjugates to bound the signed radical combination. [Rational](Elliptic/Rational.lean) gives a rational polynomial after a symplectic change of coordinates.

### Excursions and complete flow

[Poisson](Elliptic/Poisson.lean) integrates the absolutely convergent reciprocal expansion over a rational turn. [MeanField](Elliptic/MeanField.lean) differentiates the average. [Initial](Elliptic/Initial.lean) chooses an angle continuously as the second action varies and solves the initial energy equation by the intermediate value theorem. This gives initial average exactly one. [Branch](Elliptic/Branch.lean) and [Rotating](Elliptic/Rotating.lean) control the rotating equation. [Block](Elliptic/Block.lean), [Phase](Elliptic/Phase.lean), [Motion](Elliptic/Motion.lean) and [Stopped](Elliptic/Stopped.lean) turn the per-period estimates into growth of the first action, including control of partial periods.

[Slab](Elliptic/Slab.lean) rules out exit through the second action. [Transfer](Elliptic/Transfer.lean) and [Physical](Elliptic/Physical.lean) restore physical time and lift the third coordinate. [Uniform](Elliptic/Uniform.lean) gives first hitting with a uniform tracking estimate on any compact interval of positive ratios. For fixed positive scale and actions 0 < u < v, the proof permits a smooth coefficient nonnegative on the action quadrant. The exponent D, error constant and denominator threshold are fixed before the ratio and the reduced fraction. For large enough q the estimate applies when the error in approximating the ratio by p/q is at most exp(−8Dq). The [endpoint theorem](Elliptic/Endpoints.lean) states the estimate in Cartesian coordinates. [Excursions](Elliptic/Excursions.lean) assembles the actual examples. [Growth](Elliptic/Growth.lean) and [Complete](Elliptic/Complete.lean) bound the derivative of the squared radius at fixed reduced energy. [Continuation](Elliptic/Continuation.lean) extends these solutions in both time directions.

### Normal forms and invariant tori

[NormalCertificate](Elliptic/NormalCertificate.lean) and [ThreeJet](Elliptic/ThreeJet.lean) verify the low-degree normalizations. [Split](Elliptic/Split.lean) separates action monomials from the range of the homological operator. [FormalSeries](Elliptic/FormalSeries.lean), [BNF](Elliptic/BNF.lean) and [Birkhoff](Elliptic/Birkhoff.lean) extend these coefficients to all orders. [Tori](Elliptic/Tori.lean) applies Theorem 1.4. [Coexistence](Elliptic/Coexistence.lean) combines the conclusions on the same system and transports them through the required changes of variables.

### Stability for finite upper rate

[Fourier](Elliptic/Fourier.lean) solves the two homological equations. [Twist](Elliptic/Twist.lean) identifies the first nonzero twist coefficient in each variant. [Generating](Elliptic/Generating.lean) uses a type-two generating function whose quadratic correction implements the two transformations to the required order. [Normalized](Elliptic/Normalized.lean) supplies the uniform inverse-chart identity. [Ray](Elliptic/Ray.lean) and [GlobalGraph](Elliptic/GlobalGraph.lean) solve the energy equation and extend the solution over all lifted angles.

[Return](Elliptic/Return.lean) constructs the analytic one-turn map. [Exact](Elliptic/Exact.lean) derives the geometric intersection property from Hamiltonian motion. [Expansion](Elliptic/Expansion.lean) bounds the complex iterates. [Moser](Elliptic/Moser.lean) selects a subsequence with convergent fractional phases, subtracts the integer turns from the lift and applies Theorem 3.1. [Graph](Elliptic/Graph.lean) and [Sampling](Elliptic/Sampling.lean) explain why the iterate alone suffices for a barrier. [Sharp](Elliptic/Sharp.lean) supplies the hypotheses of the intermediate estimates and proves the converse and equivalence.

## How to check the proof

The command in [README](README.md) builds the library and checks the source files, the claim map, the nine types and the axiom lists. The separate Comparator run compares the Lean statements with the solution and checks its proof terms. The eight open proof bodies belong to the specification alone. To run the additional independent checks of the solution export, including the bundled nanoda, use `lake --no-cache comparator --paranoid`.

For a separate replay of the library, run `scripts/kernel_replay.sh`. It checks the compiled modules, gathers the safe declarations from all module parts and replays their export with the toolchain's checkers. The export excludes unsafe and partial compiler declarations. It is larger than the export for the eight selected statements. The command records evidence under `.lake/kernel_replay`. To include a second installation of nanoda, set `NANODA_BIN` to the absolute path of its executable.
