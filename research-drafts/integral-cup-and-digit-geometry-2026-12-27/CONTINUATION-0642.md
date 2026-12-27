# Integral cup membership and digital geometry — continuation, 27 December 2026 (06:42 UTC)

**Later result:** [Two adjacent digit tests lower the bound to 108](CONTINUATION-0831.md). The 111 construction below remains a separate earlier theorem.

**Research programme: Jason Gray and Nick Etz (Eidetic Arithmetic).** Working research drafts, not independent proof or Lean certification. Source checkpoint `25748f58a23ec076830c06a9d3981af0fd1a87bb`. Original PDF byte prefixes and all page text preserved; title-page credits added incrementally and PDF author metadata updated. TeX author and metadata credit lines retain original assistance. The earlier public [credited edition](https://github.com/eidetic-arithmetic/stupid-questions-tensor-galois-experiments/tree/2175f1bd644513c516916c5b7a6cb06657a06d59/research-drafts/integral-cup-and-digit-geometry-2026-12-27) is unaltered. The [source register](SOURCE-BLOBS.tsv) shows current source identities; [credit register](CREDIT-EDITION-0642.tsv) distinguishes original and updated hashes. This export verified file identity, PDF prefix, all page text and visible credit; original finite-check scripts/transcripts accompany the drafts. No fresh replay, LaTeX rebuild or analytical proof audit is claimed.

## Integral cup membership

- [Counting the Carries](Carry.pdf) ([source](Carry.tex), [coefficients](carry.json), [compiler](carry_program.py), [symbolic checker](check_carry.py), [data checker](check_carry_data.py)): the revised draft lowers the fixed hyperbolic undecidability upper bound to first Betti number **111**, with free homology. A second universal form at 114 is supplied by 4870 integer coefficients. This is not a sharp threshold or explicit triangulation. The previous decision through eight remains; unrestricted rank nine is open, so the threshold lies between 9 and 111 (draft claims).
- [A Rank-Two Contraction and an Exact Pairing](Rank-Two.pdf) ([source](Rank-Two.tex), [check](check_rank_two.py), [finite-field chart check](check_rank_charts.py)): exact integral pairings for rational three-forms on eight-dimensional lattices with a rational rank-two contraction, arbitrary finite wedge tests and nonzero pairing; applies to corresponding infinite-order targets at first Betti number nine. Does not give full rank-nine decidability. The earlier [Eight](Eight.pdf) and [Cartan](Cartan.pdf) are direct companions. The wider anisotropic/exceptional manuscripts are not included in this export pending their direct dependency screen.

## Digital hyperplanes and dynamics

- [How Many Trees Fit in a Slab?](Slots.pdf) ([source](Slots.tex)): finite-or-infinite criterion and root-lattice action for typical critical slabs.
- [An Address for Every Tree](Addresses.pdf) ([source](Addresses.tex)): unique integer component addresses, exact metric, and no finite typical component counts other than one.
- [One Slope, Every Number of Trees](Alcoves.pdf) ([source](Alcoves.tex)): all shifts via convex alcove regions (and an exceptional subset case); at one suitable irrational slope every allowed shape occurs, including finite distributive lattices, at full Hausdorff dimension in each interval. [Figure input](alcove-figure.tex).
- [An End at the Boundary, Two in the Interior](Interior.pdf) ([source](Interior.tex)): one-ended boundary and two-ended interior components, with exceptional subset-family rule; exact individual edge criterion.
- [The Dimension Triangle](Spectrum.pdf) ([source](Spectrum.tex)): in dimension three the attainable Hausdorff/packing dimension pairs of splitting shifts are exactly $0\\le s\\le t\\le1$, $s+t\\ge1$, including almost-everywhere connected examples. Higher-dimensional exact spectrum remains open.
- [Three Halves on the Rauzy Gasket](Three-Halves.pdf) ([source](Three-Halves.tex)): Hausdorff and packing dimensions both 3/2 for totally irrational nonuniquely ergodic Arnoux–Rauzy parameters, locally in every open patch; prescribed diverging run-length spectra. Critical-measure status remains open.

Earlier [Turns](Turns.pdf) and [Tribonacci](Tribonacci.pdf), and the exact `check_turns.py` import, are retained in this folder.
