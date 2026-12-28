# Stupid Questions: Eleven Arithmetic Experiments in Tensor Galois Theory

**Current research-draft publication credit:** Jason Gray and Nick Etz (Eidetic Arithmetic research programme). The dated research-draft guides identify credit-only changes and retain historical source provenance. Previously published paper/tag sources remain unchanged.

This release packages the paper *Stupid Questions: Eleven Arithmetic Experiments in Tensor Galois Theory* together with its standalone Lean 4.36.0 + Mathlib v4.36.0 formalization (`StupidQuestionsExperiments`, 51 audited declarations, zero `sorry`, and zero custom axioms) and deterministic Python verification suite (`scripts/check_questions.py`).

> **Companion release note.** The subsequent extensions of Sections 13, 23, and 24—the common-multiplier tower reaching rank $64{,}000$, alternating/sporadic/$\mathrm{PSL}_2(q)$ socle exclusion, nine-letter and nilpotent associative-table recovery, and quartic undecidability—are developed separately in the companion release `tensor-galois-rank64000-tower-and-quartic-undecidability`. This release digests the complete eleven-experiment manuscript (Sections 1–24).

## New research drafts — 26 December 2026

[Seven companion manuscripts on integral cup and Massey-product undecidability, mixed-radix topology, and recovery of finite group actions](research-drafts/topology-and-fixed-letters-2026-12-26/README.md). Exact PDFs, TeX, checkers and provenance; all seven finite transcripts freshly reproduced. These are independent research drafts without a new full written or Lean audit.

## Headline Results

### Unconditional Results (classical published mathematics only)

- **Theorem A (Integral quotient of orders, minimum erasing orbit, and Frobenius obstructions; §§13, 17):** Two finite free commutative unital $\mathbb{Z}$-orders $A$ and $B$ with étale rational algebras become isomorphic after tensoring with some order $C$ if and only if their integral evaluation lattices over a splitting field $K/\mathbb{Q}$ agree up to a point permutation. Any ring isomorphism $A \otimes_{\mathbb{Z}} C \simeq B \otimes_{\mathbb{Z}} C$ implies a (possibly different) $C$-algebra isomorphism, and the least erasing rank is exactly $\min_{P \in \mathcal{I}} |GP|$ (attained by the maximal order of a subfield of $K$), yielding effective division and root algorithms. Explicit cyclotomic orders agree locally everywhere, disagree globally, and have minimum erasing rank $2^k$ for any $k \ge 1$; conversely, explicit locally isomorphic split rank-$4$ Frobenius orders share all closed-surface and handle-power Smith invariants yet remain nonisomorphic after tensoring with any common order.
- **Theorem B (Anonymous operations, semilattice recovery, and supernatural clock changes; §§23–24):** For any finite group $G$ and nonempty finite $G$-set $X$, the subgroup counts $|\mathcal{L}_1(X)^H|$, $|\mathcal{L}_2(X)^H|$, and the single bit recording whether $X$ admits an $H$-invariant semilattice law determine $X$ up to $G$-equivariant bijection. Without the semilattice bit, an infinite prime-order family of size $p^p$ gives isomorphic $C_p$-sets of operations at every positive arity; on four letters, the involutions $2C_2$ and $2C_1 + C_2$ both admit $65{,}536$ invariant binary tables, yet one has a Cartesian square root and the other does not, while associative tables separate them ($48$ vs. $132$) and semilattices separate them ($0$ vs. $6$). Product-preserving clock changes are classified by supernatural numbers, and ordinary cardinality is the unique self-consistent Burnside count.
- **Theorem C (Balanced-cut digit independence and octal shadow resolution; §§3, 14):** Folding the first $m^2$ base-$b$ digits of a fixed real algebraic irrational at dyadic scale $m = 2^j$ into an $m \times m$ array, the quantitative Subspace Theorem (Bugeaud–Evertse Theorem 5.1) plus a rearrangement-determinant bound show that on a density-one set of dyadic scales $j$, the first $k = \lfloor c\sqrt{\log j / \log\log j}\rfloor$ rows and the all-ones row remain linearly independent over $\mathbb{Q}$ after any $D = \lfloor \exp(c\sqrt{\log j \log\log j})\rfloor$ adversarial column erasures. Unconditionally, for $2^j$-bit integers, the $j$ coordinate-direction pair-sum shadows leave precisely one ambiguous unordered pair (even vs. odd digit-parity masks), separated for every $j \ge 1$ by a single base-$8$ digit sum.
- **Theorem D (Prime-tensor basis complexity, code recovery, and fractional copies; §§1, 8, 11, 15, 16):** For an $n$-dimensional binary space $V$ on distinct primes $p \equiv 1 \pmod 4$, every basis $\mathcal{B}$ gives product-order index $\prod_p p^{2^{n-2}(w_p - 1)}$; finding the unique minimizing unordered basis is NP-hard (even with polynomially bounded primes, reducing from Vardy's theorem), admits a $2^h \operatorname{poly}$-time parity-check algorithm, and the unordered multiset of all basis indices recovers $V$ completely. For finite Frobenius sets, the least auxiliary size $Z$ with $X \times Z \simeq Y^r \times Z$ is computed exactly by restriction to $d \mid L$, root extraction, and the prime-power lifting test $d_j \mid c_j$.
- **Theorem E(1) (Unconditional Rédei slice realization and minimal reading field; §§4, 12):** For any admissible list of $m$ primes ($p_i \equiv 1 \pmod 8$, pairwise quadratic residues), every binary prescription on its $s = \binom{m}{2}$ pairs is realized by a new admissible prime of natural density $2^{-2 - m - s}$, and for any slice function $f \colon \mathbb{F}_2^s \to S$ with translation-period group $P(f)$, the unique smallest Galois reading field with rejection of ineligible primes is $L^{P(f)}$.
- **Theorem F (Optimal $\mathbb{F}_8$ offspring, delayed number fossils, coprime scattering, and first contacts; §§2, 5, 9, 10, 18, 19, 21, 22):** Two locally irreducible seven-product bilinear multipliers for $\mathbb{F}_8 = \mathbb{F}_2[z]/(z^3 + z + 1)$ (neither admitting any two-for-one pure-tensor substitution) recombine without repair into an optimal six-product child, with precisely $4$ valid subsets among all $2^{14} = 16{,}384$ pooled subsets. For multi-readout number fossils, unrestricted integral realization obeys an exact local-to-global principle, whereas under a box entry bound $h + 1$ ($h = p^a$, $p \ge 5$, $a \ge 1$) an explicit three-step two-readout fossil has exact two-state realizations separately and jointly modulo $p^j$ for $1 \le j \le 2a$, yet jumps to dimension $3$ at depth $2a + 1$ and over $\mathbb{Z}$ (where every exact two-state transition matrix has a diagonal entry $\ge h^2 - h/2$). Coprime mixed-radix collisions uniquely recover digit values and positional weights $P = p$, $Q = q$, and simultaneous base-$2$/base-$3$ carry-free first contacts satisfy $N^{1+\eta} \ll \sum_{t < N} A(t) \ll N^{\log_2 3}$ with $\eta > 0$.

### Conditional Results (explicitly naming external analytic or tensor-geometric inputs)

- **Theorem E(2) (GRH online Rédei bit cost; §§4, 12):** Assuming Dedekind GRH (as asserted in OpenAI's December 11, 2026 preprint) for the eligibility field $B$ and its quadratic subextensions in $L$ alongside Grenié–Molteni's explicit Chebotarev bound, worst-case sequential height satisfies $H(n) \le (n-1)^2 + (n-1) + O(\log(n+1))$, typical online construction of a uniform random $n$-vertex array succeeds with probability $1 - O(n^{-2})$ at sharp leading log-height $\binom{n-1}{2} + 2(n-1) + O(\log n)$, and every slice is realized by a two-prime product at that same leading bit budget.
- **Theorem E(3) (Three-terminal layered-medium optics; §20):** The exact integral asymptotic cost per copy of sharing a size-$d$ index at terminals $A, B, C$ is at most $\tfrac{1}{2}(D_{AB} + D_{BC} + D_{CA})\log_2 d$ unconditionally via a Behrend progression-free triangle construction. Assuming OpenAI's December 11, 2026 planar two-error arithmetic tensor lower bound, this price is sharp even with simultaneous ordinary and $2$-adically divisible errors, and across a two-medium interface the optimal construction uses two distinct interface crossings.

## Paper, Formalization, and Witness Map

- **Paper:** [`papers/stupid-questions-tensor-galois-experiments/Stupid-Questions-Eleven-Arithmetic-Experiments.pdf`](papers/stupid-questions-tensor-galois-experiments/Stupid-Questions-Eleven-Arithmetic-Experiments.pdf) (source `.tex` alongside it)
- **Claim-by-claim proof audit (`[L]` / `[L+C]` / `[L+W]` / `[W]`):** [`papers/stupid-questions-tensor-galois-experiments/PROOF-AUDIT.md`](papers/stupid-questions-tensor-galois-experiments/PROOF-AUDIT.md)
- **Lean 4.36.0 library:** [`Lean/StupidQuestionsExperiments.lean`](Lean/StupidQuestionsExperiments.lean) and submodules under [`Lean/StupidQuestionsExperiments/`](Lean/StupidQuestionsExperiments/) (51 audited declarations, zero `sorry`, and zero custom axioms; see [`Lean/AXIOM-AUDIT.txt`](Lean/AXIOM-AUDIT.txt)):
  - `FieldOffspring.lean`: mixed associator (§9), $\mathbb{F}_8$ field laws, Parents $A$ and $B$, optimal 6-product Child $C$, exact classification of all $16{,}384$ subsets via 12-row $\mathbb{F}_2$ dual certificate, Hamming optimality $r \ge 6$, and impossibility of any 2-for-1 fusion (§21).
  - `AnonymousLaws.lean`: general finite-group semilattice $\iff$ fixed-point theorem, prime-order operation-count collision, exact four-letter binary (`65,536`), associative (`48` vs. `132`), and semilattice (`0` vs. `6`) counts, square-root separation (§23), and Burnside self-consistency (§24).
  - `DigitsAndCodes.lean`: exact parity-mask product identity and unconditional octal separation for every $j \ge 1$ (§14), log-prime telescoping dominance and binary-code circuit determination (§15), first-contact uniqueness (§2), and strict positivity $\eta > 0$ (§18).
  - `ScatteringAndOptics.lean`: full Yang–Baxter mixed-radix braid (§5), full Theorem 19.1 coprime place-value recovery over any commutative ring (§19), three-arm $3\sqrt{3}/2$ planar bound (§7), full Gromov-radius 1-Lipschitz three-terminal metric cut packing, and Behrend progression-free sphere lemma (§20).
  - `OrdersAndFossils.lean`: unital commutative isotopy reduction (§1), `C_1 + C_3` root obstruction (§8), LCM/GCD erasing identity (§11), full fractional cycle-lifting batch characterization (§16), Galois-descent evaluation-matrix invariance (§13), 4-vs.-2 glued-order idempotent separation (§17), and complete formalization of Theorem 22.2 delayed height obstruction and integral entry lower bound (§22).
  - `Hypotheses.lean` & `MainTheorems.lean`: explicit `Prop` hypothesis records (never `axiom`) and headline wrappers `theorem_A` through `theorem_F`.
- **Deterministic Python witness suite:** [`scripts/check_questions.py`](scripts/check_questions.py) and expected transcript [`scripts/checks.txt`](scripts/checks.txt).

## Verification

Exact Python witness suite (Python 3.10+, standard library only):

```bash
python3 scripts/check_questions.py | diff -u scripts/checks.txt -
```

Full verification (SHA-256 manifest, Python witness diff, Lean 4.36.0 build, and axiom audit) from a clean clone of this repository:

```bash
bash scripts/verify.sh
```

Inside the parent research repository (reusing the shared Mathlib cache):

```bash
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

## Open Work and TODOs

### Open Mathematical Questions

- **Rédei worst-case single prime and joint constant (§12):** Close the factor-of-two gap between the worst single-prime GRH bound and the online counting benchmark, beat the sequential leading constant for simultaneous joint choice of all $n$ primes, and construct an explicit high-rank triple-linking family with superlinear minimum prime height.
- **Integral order erasure beyond powers of two (§13):** Determine which positive integers beyond $2^k$ arise as minimum erasing ranks (including odd minimum ranks, pursued further in the companion release `tensor-galois-rank64000-tower-and-quartic-undecidability`), test uniqueness of exact tensor factorization for generically split orders, and certify an explicit stable root that is not an exact root.
- **Balanced-cut digit arrays (§14):** Remove the density-one exception on dyadic scales $j$, or obtain a nonvanishing singular-value tail / positive entropy density without assuming normality.
- **First-contact growth and noncoprime scattering (§§18–19):** Narrow the gap between $N^{1+\eta}$ ($\eta \approx 0.0218$) and $N^{\log_2 3}$ for simultaneous base-$2$/base-$3$ carry avoidance, and classify inverse place-value recovery for noncoprime independent radices.
- **Four-terminal and variable-capacity optics (§20):** Extend the sharp three-terminal price to four or more terminals and test whether the two-error lower bound persists when distinct summands may allocate different edge capacities at equal total cost.
- **Larger recombinant offspring (§21):** Pool instructions from established larger finite-field or matrix-multiplication algorithms to construct genuine recombinant speedups beyond the 14-instruction $\mathbb{F}_8$ pool.
- **Global gluing from marked histories (§§17, 22):** Characterize the minimal marked-boundary or multi-readout observables that detect a global gluing without receiving a globally matched basis.
- **Anonymous associative-table recovery (§§23–24):** Determine how much of a finite alphabet and group action is recovered from anonymous associative tables and pairwise agreement sizes alone up to renaming and opposite multiplication (extended through 9 letters and nilpotent actions in the companion release).

### Remaining Formalization and Release TODOs

- **Deeper Lean formalization (v2):** Formalize subgroup-lattice Möbius inversion for Theorem 23.1, Lovász proper-image inclusion-exclusion for Theorem 13.1, Smith normal form local-to-global equivalence for Proposition 22.1, and AM–GM digit-cycle averaging for Proposition 18.1.
- **Release finalization:** Confirm author-line convention, run a clean-clone CI dry run via `prepare-release.py`, tag `v1.0`, and archive on Zenodo.

## Credit and AI Acknowledgement

Assisted by OpenAI Astra and Anthropic Claude.

---

Part of the `eidetic-arithmetic` release series.

- [Can a Massey product cancel an identity matrix? — 26 December 2026](research-drafts/massey-identity-matrix-2026-12-26/README.md): exact original sources, checker materials and scope notes.

- [Sharp topological thresholds and digit exchange — 26 December 2026](research-drafts/sharp-topological-thresholds-2026-12-26/README.md): seven research drafts on degree-two squares and products (dimension six), ordinary fourfold Massey zero and fivefold definedness (dimension $5p-2$), cup membership through first Betti number seven, mixed-radix universal groups and topology, single-circle intersections between norm-minimizing fibers, and finite digit-space homotopy retractions. Exact originals and source-reported checks; no new independent certification.

- [Sharp topology and mixed-radix continuation — 27 December 2026](research-drafts/sharp-topological-thresholds-2026-12-26/README.md#six-further-manuscripts-27-december-2026-through-0042-utc): six additional research drafts, including every ordinary fourfold degree list ≥3 on triangle-free graphs, sharp connected spherical intersection dimension, explicit genus-960 bundle block data, scalar braid phases and exact word memory. Exact source and finite check transcripts, independent proof audit not claimed.

## Additional dated research drafts — 27 December 2026 UTC

- [Exchange spaces and mixed multiplication tables](research-drafts/exchange-spaces-and-mixed-tables-2026-12-27/README.md): two presentations of one cyclotomic ring and relabelled single-table universality, digit exchange homology and universal covers, exact finite phase/representation costs, and a finite-trace formulation of Furstenberg's conjecture. Eight manuscript pairs with original verification artifacts; draft status and proof scope documented.

- [Integral cup membership and digit geometry — 27 December 2026](research-drafts/integral-cup-and-digit-geometry-2026-12-27/README.md): ten dated research drafts: hyperbolic undecidability at first Betti number 136 (not sharp), decision through eight, restricted rank-nine Cartan and tangent cases, digit-memory rank, rational slabs, finite-field directions, Tribonacci splitting shifts and Rauzy turn criteria. Exact source and finite verification artifacts, limited proof scope documented.

- [Integral cup membership at Betti 111 and digital-component spectra — continuation (27 December 2026)](research-drafts/integral-cup-and-digit-geometry-2026-12-27/CONTINUATION-0642.md): eight revised/new credited research drafts with exact source provenance and checker material; unrestricted rank-nine decision remains open.

- [Cup membership bound 108 and cubic commuting-plane family obstruction — continuation (27 December 2026)](research-drafts/integral-cup-and-digit-geometry-2026-12-27/CONTINUATION-0831.md): two further credited drafts, revised upper bound and restricted family theorem; unrestricted rank-nine remains open.

- [Cup membership bound 104 and universal signed quartic in 45 unknowns (27 December 2026)](research-drafts/integral-cup-and-digit-geometry-2026-12-27/CONTINUATION-1042.md): exact original draft and checker; neither bound is claimed optimal.

- [Cup membership upper bound 100 — 27 December 2026](research-drafts/integral-cup-and-digit-geometry-2026-12-27/quaternion-rows/README.md): four quaternion rows per sign and fresh exact checker replay.

- [Cup membership upper bound 99 — 27 December 2026](research-drafts/integral-cup-and-digit-geometry-2026-12-27/three-equations/README.md): two witness eliminations by a cross product; exact PDF and fresh 99-generator checker replay.

## Sharp subspace-trade support and variable-count thresholds — 28 December 2026 UTC

[Research-draft guide, exact source and verification scope](research-drafts/subspace-trades-and-root-counts-2026-12-28/README.md). Earlier editions are preserved; no external referee or new kernel certification is implied.

## Further tensor experiments — exact coordinates, equation thresholds, three strands and hidden axes (28 December 2026 UTC)

[Four dated research manuscripts, exact check sources and the independent Hiding audit](research-drafts/coordinates-equations-strands-hiding-2026-12-28/README.md). Proof boundaries and provenance are explicit; the earlier Common Part / Hands edition is retained.
