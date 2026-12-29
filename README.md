# An Explicit Polynomial Hamiltonian's Equilibrium Is Unstable Exactly When Rationals Approximate Its Irrational Frequency Ratio Faster Than Every Exponential Rate

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/JJDPC.LTSSN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25748217  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25748216

## Abstract

We study an explicit polynomial Hamiltonian of degree ten with two degrees of freedom. It has an elliptic equilibrium with frequencies α and −1, where α > 0 is irrational. We prove that this equilibrium is Lyapunov unstable if and only if α is approximated by rational numbers faster than every exponential rate, that is, if and only if limsup_{q→∞} q⁻¹ log(1/dist(qα, Z)) = ∞. The unstable parameters form a residual set of Lebesgue measure zero. For each of them, orbits that start arbitrarily close to the equilibrium reach arbitrarily large distances, although analytic invariant tori have density one at the equilibrium. The same criterion holds for a polynomial variant of degree at most 18 whose solutions all exist for all time. In three degrees of freedom, for every nonresonant frequency vector whose entries do not all have the same sign, we construct a polynomial Hamiltonian of degree at most 12 with the same instability. This includes Diophantine frequency vectors. The proof of instability averages over a resonance on energy levels close to that of the equilibrium, and the proof of stability finds an invariant circle of a high iterate of the return map.

## Contents

- `paper/polynomial_hamiltonian_instability_v1.pdf`: the paper (v1, 8 pages).
- `paper/polynomial_hamiltonian_instability_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 10:35:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982154** (`2026-12-29 11:02:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
