# Sharp topological thresholds and digit exchange — research drafts, 26 December 2026 UTC

Five original companion manuscripts extending the December 26 topology and arithmetic drafts. They are research drafts, not independently certified results. Exact PDF, TeX and original finite checkers/transcripts are preserved.

- **[Even Squares on One Six-Manifold](Even-Squares.pdf)** ([source](Even-Squares.tex), [checker](check_even.py)): claims the sharp dimension six for undecidability of degree-two integral square membership and single degree-two cup-product membership on closed simply connected manifolds. On a fixed smooth spin six-manifold with free even cohomology, primitive target planes encode every computably enumerable set by their rows while rational, real, p-adic integral and finite-ring tests pass. The lower-dimensional algorithm and surgery are written, not finite computations. Source first commit 2026-12-26 23:51:00 UTC.
- **[Seven Generators Still Allow a Decision](Seven.pdf)** ([source](Seven.tex), [checker](check_seven.py)): claims a uniform algorithm for integral single cup membership of degree-one classes on oriented closed three-manifolds through first Betti number seven, including torsion in first homology. With free first homology, seven is claimed the first rank where all local tests can pass while integral membership fails; undecidability at rank eight is not established. Source first commit 23:47:06 UTC.
- **[The First Dimension for an Undecidable Massey Product](Sharp-Dimension.pdf)** ([source](Sharp-Dimension.tex)): claims dimension exactly $5p-2$ for undecidability of ordinary integral fourfold Massey zero membership and fivefold definedness on closed $(p-1)$-connected manifolds for $p\ge2$. In particular eight for simply connected degree-two examples and thirteen for degree-three two-connected examples. Lower bound covers arbitrary positive input degrees and torsion. The construction gives a fixed smooth manifold with free integral cohomology and a varying single input, even where rational, real, p-adic integral and finite-ring tests pass. No dedicated checker is supplied for this source. Source first commit 23:46:07 UTC.
- **[A New Base Suspends the Universe](Suspension.pdf)** ([source](Suspension.tex), [checker](check_suspension.py)): the manuscript claims the universal cover of digit exchange for radices with some multiplicatively independent pair is a wedge of double suspensions, adjoining a coprime radix suspends it, and every finite complex's third suspension occurs as a wedge summand for a squarefree list. In particular every finite abelian group occurs as a direct summand of $\pi_4$. Source first commit 23:43:10 UTC.
- **[Who Taught the Digits to Count?](Exchange.pdf)** ([source](Exchange.tex), [checker](check_exchange.py)): claimed exact universal group classification for ordered mixed-radix exchanges with values in arbitrary groups. A multiplicatively independent pair forces common translation even without coprimality; all radices powers of one base instead give a free group times a free abelian group. Pairwise coprime lists also give the first nonzero higher homotopy module of the universal cover. Source first commit 23:24:49 UTC.

## Read the prerequisites

The preceding public [topology collection](../topology-and-fixed-letters-2026-12-26/README.md) contains the exact [One Manifold](../topology-and-fixed-letters-2026-12-26/One-Manifold.tex), [Every List](../topology-and-fixed-letters-2026-12-26/Every-List.tex), [Intersections](../topology-and-fixed-letters-2026-12-26/Intersections.tex) and [Two Ends](../topology-and-fixed-letters-2026-12-26/Two-Ends.tex) sources. The blob identities of those four sources were verified against their indicated private research editions. The [original paper](../../papers/stupid-questions-tensor-galois-experiments/Stupid-Questions-Eleven-Arithmetic-Experiments.tex), §§5 and 19, has the earlier place-value experiment; Exchange reconstructs it for arbitrary group valuations. Suspension cites Exchange itself. Original private links embedded in exact TeX/PDF are unmodified; the public references above replace those links for reading.

## Verification and provenance

Source snapshot `dc6d1b5a8f70685a4172b49d2be3c2c0de0ecd39`. [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) records exact original Git object identities. [SHA256SUMS](SHA256SUMS) records checksums of all 18 original files. No fresh independent written proof audit, Lean replay or TeX rebuild is claimed. The original four Python transcripts report finite tests; they do not certify the unbounded decision, surgery, topology or homotopy claims.

Run the supplied standard-library checkers (Python 3; see each script and transcript):
```sh
sha256sum -c SHA256SUMS
for n in even seven suspension exchange; do
  python3 -B "check_${n}.py" | diff -u "${n}-checks.txt" -
done
```
Sharp-Dimension has no dedicated checker at the pinned revision. In particular the finite arithmetic checks in the two earlier companion manuscripts are not a certificate of the surgery argument. All manuscripts retain their authors' original bylines.
