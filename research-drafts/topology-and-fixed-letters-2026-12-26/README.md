# Cohomology, topology and recovery of actions — 26 December 2026 research drafts

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/stupid-questions-tensor-galois-experiments/tree/a2e6a7638307a5f024738943a5d43b8c4c28dff8/research-drafts/topology-and-fixed-letters-2026-12-26). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

Research program of Jason Gray, assisted by OpenAI Codex. Exact original sources and PDFs pinned to Math revision `a4ef9a0ccba50b4703186802d6ab6147781b07ed`. Each manuscript is a distinct mathematical result; these are research proofs, **not** part of the earlier 51-declaration Lean certificate.

| Manuscript | Scope of the new claim |
|---|---|
| [Two Isolated Vertices](Two-Vertices.pdf) · [source](Two-Vertices.tex) | Integral cup factorization of degree 3 times 3 on complex moment-angle spaces is NP-complete and decidable with a bound; other pairs of factor degrees ≥3 are undecidable on suitable fixed spaces. Single squares in even degree ≥4 can encode undecidable problems. |
| [One Homogeneous Polynomial and Every Enumerable Set](Every-List.pdf) · [source](Every-List.tex) | A fixed homogeneous Milnor fiber with a cohomology plane whose cup-product rows encode enumerable sets; rational/local and finite-ring tests pass. Also a fourfold Massey formulation. |
| [Which Curves Are Intersections?](Intersections.pdf) · [source](Intersections.tex) | On a suitable fixed closed hyperbolic three-manifold, integral primitive homology classes given by intersection of two connected embedded surfaces encode an enumerable set of parameters. The same construction gives a degree-one fourfold Massey question. |
| [An Undecidable Question on One Smooth Manifold](One-Manifold.pdf) · [source](One-Manifold.tex) | Fixed closed smooth 2-connected 20-manifold with torsion-free integral cohomology; ordinary fourfold Massey zero membership on a line is undecidable although each instance has local, rational and finite-ring zero membership. |
| [When a Massey Product Changes Its Mind](Massey.pdf) · [source](Massey.tex) | Ordinary versus fixed-support defining systems and the precise sphere-dimension/length threshold in the specified two-clique construction. |
| [The Two Ends of a Number](Two-Ends.pdf) · [source](Two-Ends.tex) | Opposite mixed-radix gluing spaces agree in homology and after suspension, can differ in products; exact minimum product of bases for torus retracts, 44,100 for two circles. |
| [The Fixed Letters of an Unknown Alphabet](Fixed-Letters.pdf) · [source](Fixed-Letters.tex) | Equivariant associative-table counts after adjoining known alphabets recover fixed counts, and subgroup restrictions recover all finite group actions. |

The references between these new manuscripts point to their original pinned research locations; the corresponding manuscript files are available together here. Earlier experiments and the Arithmetic of Arithmetics are in the [main release](../../README.md) and [public companion](https://github.com/eidetic-arithmetic/tensor-galois-rank64000-tower-and-quartic-undecidability).

## Reproduction and limits

Run Python 3.10+ with ordinary assertions enabled, in this directory.

```bash
python3 -B check_ends.py | diff -u ends-checks.txt -
python3 -B check_massey.py | diff -u massey-checks.txt -
python3 -B check_manifold.py | diff -u manifold-checks.txt -
python3 -B check_braid.py | diff -u braid-checks.txt -
python3 -B check_fiber.py | diff -u fiber-checks.txt -
python3 -B check_vertices.py | diff -u vertices-checks.txt -
python3 -B check_mark_contrast.py | diff -u mark-checks.txt -
sha256sum -c SHA256SUMS
```

All seven original checkers were freshly run and reproduced their complete supplied transcripts byte for byte. These finite mathematical checks are not independent verification of the undecidability reductions, topology realization arguments, external theorems, or full analytic limits. No new Lean proof or peer review is claimed. The original PDFs are preserved without a new TeX build.

[Exact source manifest](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS).
