# An Explicit Polynomial Hamiltonian's Equilibrium Is Unstable Exactly When Rationals Approximate Its Irrational Frequency Ratio Faster Than Every Exponential Rate

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JJDPC.LTSSN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748217  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748216

## Abstract

We study an explicit polynomial Hamiltonian of degree ten with two degrees of freedom. It has an elliptic equilibrium with frequencies α and −1, where α > 0 is irrational. We prove that this equilibrium is Lyapunov unstable if and only if α is approximated by rational numbers faster than every exponential rate, that is, if and only if limsup_{q→∞} q⁻¹ log(1/dist(qα, Z)) = ∞. The unstable parameters form a residual set of Lebesgue measure zero. For each of them, orbits that start arbitrarily close to the equilibrium reach arbitrarily large distances, although analytic invariant tori have density one at the equilibrium. The same criterion holds for a polynomial variant of degree at most 18 whose solutions all exist for all time. In three degrees of freedom, for every nonresonant frequency vector whose entries do not all have the same sign, we construct a polynomial Hamiltonian of degree at most 12 with the same instability. This includes Diophantine frequency vectors. The proof of instability averages over a resonance on energy levels close to that of the equilibrium, and the proof of stability finds an invariant circle of a high iterate of the return map.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_polynomial_hamiltonian_instability/tree/main/lean (checked with `lake comparator` and `nanoda`).

All main results of version 1 of the paper (Theorem 1.1(a)–(d) and Theorem 1.2(a)–(c), nine Lean statements) are proved in Lean 4 given two cited theorems from the literature, with no `sorry` in the proof library (`Elliptic/` and `RegistrySolution.lean`; `RegistryChallenge.lean` holds only the nine open challenge declarations compared by `lake comparator`) and no custom axioms. Four of the nine statements are proved directly, and five take one of the two cited theorems—Eliasson, Fayad, and Krikorian (Theorem 1.4, analytic KAM torus density) or Legoll, Luskin, and Moeckel (Theorem 3.1, Moser's invariant curve theorem)—as an explicit hypothesis (`Elliptic.BNF.External` and `Elliptic.Moser.External`); these two outside theorems are not proved in this repository.

See [lean/README.md](lean/README.md) for the statement summary, explicit cited hypotheses, and verification instructions (`scripts/check.sh && lake --no-cache comparator`), [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for the proof guide, and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) for the claim map.

## Contents

- `paper/polynomial_hamiltonian_instability_v1.pdf`: the paper (v1, 8 pages).
- `paper/polynomial_hamiltonian_instability_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of Theorems 1.1 and 1.2 (v1).
- `LICENSE`: copyright and license terms.
- `SHA256SUMS`: checksums of the files.
- `timestamps/`: cryptographic timestamp proofs (`v1/` for the paper, `lean_v1/` for the Lean 4 formalization).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polynomial_hamiltonian_instability/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polynomial_hamiltonian_instability/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:35:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982154** (`2026-12-29 11:02:16 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polynomial_hamiltonian_instability/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polynomial_hamiltonian_instability/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (116 files: Lean 4 formalization in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 16:52:30 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
