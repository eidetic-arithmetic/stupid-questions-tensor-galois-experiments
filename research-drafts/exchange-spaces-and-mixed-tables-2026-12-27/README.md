# Exchange spaces and mixed multiplication tables — research drafts (27 December 2026 UTC)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/stupid-questions-tensor-galois-experiments/tree/a2e6a7638307a5f024738943a5d43b8c4c28dff8/research-drafts/exchange-spaces-and-mixed-tables-2026-12-27). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

Eight companion manuscripts from the research program of Jason Gray, with OpenAI Codex at his direction. Exact manuscript PDF and TeX, construction and verification scripts, source-reported finite transcripts, and [source inventory](SOURCE-BLOBS.tsv) at the 27 December 2026 02:42 UTC working-source pin `36426f0cbaee9494e1382649cd82dfae30f4f10d`. These are **research drafts**, not new Lean-certified theorems, and no comprehensive priority review or independent mathematical proof replay is claimed. Earlier releases remain unchanged.

## Associativity between two presentations of one ring

- [Two Bases of the Same Number Field](Two-Bases.pdf) ([TeX](Two-Bases.tex)): independently varying the differing structure constants while fixing all common entries and enforcing associativity realizes every affine scheme of finite type over integers with two disjoint integral sections, using two integral bases of a cyclotomic ring. In the real coefficient box the solutions realize every finite polyhedron; the literal copies recover vertices and polynomial paths detect faces. A prescribed power-of-two edge motion degree (from four) is possible. This uses the specified matching of both bases; the ring itself remains fixed.
- [What If Both Parents Are the Same Table?](Twins.pdf) ([TeX](Twins.tex)): a single integral basis and fixed pairwise relabeling suffice, with every finite polyhedron with two nonadjacent vertices or every affine scheme with two disjoint integral sections. The involution interchanges two copies glued at a section, the affine quotient retains the prescribed scheme, and its fixed subscheme is the first infinitesimal neighborhood of the section; distinguish this from the orbit relation on points over rings with zero divisors. A section may have a full symmetric Galois orbit. The result does not apply to unrestricted linear changes of basis. [Shared constructor](mixed_bases.py), [basis checks](check_bases.py), and [relabelling checks](check_twins.py).

## Digit exchange from the two ends

- [Can You Hear the Bases?](Hear.pdf) ([TeX](Hear.tex)): for powers of one primitive base, integral homology is torsion-free and ordinary Betti numbers recover the full multiset of radices. Example: `(2,2,64)` and `(4,4,8)` have the same fundamental group and Euler characteristic, but second Betti numbers 69 and 29.
- [A Fork at Each End](Forks.pdf) ([TeX](Forks.tex)): the universal cover for powers of one base splits as wedges of double suspensions of slabs, forgetting the base. There are countably many sphere wedge summands in each dimension 2 through the number of alphabets; they give the full homotopy type if a primitive alphabet is present or there are at most four alphabets. In general that sphere classification remains open. The independent-base companion gives the broader double-suspension result.
- [A Question Mark in a Word of Digits](States.pdf) ([TeX](States.tex)): with a multiplicatively independent pair of radices, finite machines and no-zero-word matrix realizations recognize the same phases. A sign family has sharp costs (2^L) states, (L+1) dimensions and (sqrt{L+1}) uniform Hilbert norm under the manuscript's stated constraints.
- [Where the Extra Two Comes From](Index.pdf) ([TeX](Index.tex)): period-index classification for rational twisted digit exchange with a multiplicatively independent pair; exact minimum dimensions vary by arithmetic of the radices even for the same alternating pairing, with the stated exceptional factor at two.
- [Every Matrix Forgets a Word](Atoms.pdf) ([TeX](Atoms.tex)): two opposite irrational exchange phases in the binary/ternary example force every finite-dimensional representation to kill a word, while a single irreducible representation can be injective on all linear combinations through any prescribed length. Minimum sizes are of orders (3^L) in the simple/semisimple setting and (3^{L/2}) without those restrictions; the shared cut method generalizes to arbitrary radices/phases.
- [Why Is the Trace Real?](Real-Trace.pdf) ([TeX](Real-Trace.tex)): three specified unitary relations force the first matrix's trace to be real in finite dimension; the analogous assertion for diffuse spectral distribution of a tracial state is equivalent to Furstenberg's times-two, times-three measure conjecture, not a proof of that open conjecture. The manuscript gives related finite rank-error and exact/approximate separation statements. Prior operator-algebra formulations by Bruce–Scarparo and Burton–Panangaden are cited in the exact manuscript.

## Proof dependencies and reproduction

Earlier public dependencies are [the original Stupid Questions paper](../../papers/stupid-questions-tensor-galois-experiments/Stupid-Questions-Eleven-Arithmetic-Experiments.pdf), [Every-List](../topology-and-fixed-letters-2026-12-26/Every-List.tex), [Exchange](../sharp-topological-thresholds-2026-12-26/Exchange.tex), [Suspension](../sharp-topological-thresholds-2026-12-26/Suspension.tex), [Phases](../sharp-topological-thresholds-2026-12-26/Phases.tex), and [Memory](../sharp-topological-thresholds-2026-12-26/Memory.tex); the latter five match the current working source blobs. The cross-cited Two-Bases, States, Real-Trace, and Hear manuscripts appear in this package. Exact historical citations are retained; the public links here are alternatives to the archival working-repository citations.

Python 3, standard library and SymPy 1.14 for the index and trace checkers. In this directory, reproduce the supplied source-reported transcripts:

```sh
python3 -B check_bases.py | diff -u bases-checks.txt -
python3 -B check_twins.py | diff -u twins-checks.txt -
python3 -B check_hear.py | diff -u hear-checks.txt -
python3 -B check_forks.py | diff -u fork-checks.txt -
python3 -B check_states.py | diff -u states-checks.txt -
python3 -B check_index.py | diff -u index-checks.txt -
python3 -B check_atoms.py | diff -u atom-checks.txt -
python3 -B check_shared_cuts.py | diff -u shared-cut-checks.txt -
python3 -B check_trace.py | diff -u trace-checks.txt -
sha256sum -c SHA256SUMS
```

The source transcripts cover, among other tests, sizes 1–200 for the arithmetic tags, 18,800 pair tests in the large relabelled ring, 117 digit spaces and 3,041 strips, 51,609 phase tables, and finite orbit and rank calculations. The trace checker includes numerical checks as identified in its transcript. Exact byte identities of all 35 original files were verified on transfer. A fresh execution of the finite suites, TeX build, and independent general theorem audits are not asserted here.
