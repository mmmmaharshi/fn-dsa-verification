# Falcon Round 3 v1.2 reference specification

## Pinned reference

- Title: Falcon: Fast-Fourier Lattice-based Compact Signatures over NTRU
- Version: Specification v1.2, 01/10/2020
- Venue: Round-3 submission to the NIST Post-Quantum Cryptography
  Standardization process (finalist).
- URL: https://www.falcon-sign.info/falcon.pdf
- Local reference C sources in this workspace:
  `code/falcon-validation/falcon-round3-fpu/falcon512fpu/` and
  `code/falcon-validation/falcon-round3-fpu/falcon1024fpu/`.

## Why this reference

FIPS 206 (FN-DSA) is still in development. Falcon Round 3 v1.2 is a public,
fixed, and widely reviewed specification. It gives a concrete target for the
fixed-point and format-equivalence work while FIPS 206 remains pending.

## What this reference fixes

- Parameters: Falcon-512 (n = 512) and Falcon-1024 (n = 1024), q = 12289.
- Integer and floating-point algorithm definitions for key generation,
  signing (including the Gaussian sampler and rejection loop), verification,
  and key/signature encodings.
- The reference implementation used for alignment and test vectors.

## Boundary note

The named reference for the bounded FN-DSA/Falcon result is Falcon Round 3
v1.2. Claims about the final FIPS 206 standard remain blocked until the
final FIPS 206 text is available.
