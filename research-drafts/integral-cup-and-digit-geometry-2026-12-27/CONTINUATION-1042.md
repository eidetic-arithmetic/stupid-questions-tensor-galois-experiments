# One Mask for Two Tests — continuation (27 December 2026)

**Jason Gray and Nick Etz.** Research draft.

- [One Mask for Two Tests](Three-Digits.pdf) · [TeX](Three-Digits.tex)
- [Exact checker](check_three_digits.py) · [source-reported checks](three-digits-checks.txt)

The manuscript claims universality of one integral quartic with 45 signed unknowns besides the input parameter, and a fixed hyperbolic closed three-manifold with first Betti number 104 (surface-bundle version 105). This improves the previous bound 108, not an optimality claim. It relies on the signed Lucas equations and surgery/bundle construction in [Carry](Carry.pdf) and the earlier [Two-Digits](Two-Digits.pdf). The direct checker import [check_carry.py](check_carry.py) is byte-identical to the pinned source. The source transcript reports 4,596 alternating terms, 20 integral lifts, 32,008 three-digit tests, 9,900 spaced coefficient tests, and four full block tests. A fresh independent execution of the byte-identical checker and its direct dependency passed with exactly the same transcript; see [fresh replay](THREE-DIGITS-REPLAY-2026-12-27.txt). This is finite/symbolic verification, not a complete independent proof audit or Lean verification. Unrestricted Betti-nine decision remains open.

## Provenance

Source Math revision `528505190a3273b96715814a7986933d5d4a7eae` (27 December 2026, 10:42:08 UTC). All listed original Git blobs are byte-identical to the pinned source. Earlier public editions remain preserved.

| Original path | Git blob SHA |
| --- | --- |
| `research/tensor-galois/stupid-questions/three-digits-checks.txt` | `108c14a8c7e8286e48762fc10143b90d3e719686` |
| `research/tensor-galois/stupid-questions/check_three_digits.py` | `59ac6b3529e9915cc7236651543f959468f93642` |
| `research/tensor-galois/stupid-questions/Three-Digits.tex` | `758bdb0060d05ed6728045f511a490f45d3d3aad` |
| `research/tensor-galois/stupid-questions/Three-Digits.pdf` | `17c8684ea2074424d3f88b99837b9739549d2750` |
