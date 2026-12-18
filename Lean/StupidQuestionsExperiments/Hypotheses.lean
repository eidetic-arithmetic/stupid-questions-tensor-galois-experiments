import StupidQuestionsExperiments.FieldOffspring
import StupidQuestionsExperiments.AnonymousLaws
import StupidQuestionsExperiments.DigitsAndCodes
import StupidQuestionsExperiments.ScatteringAndOptics
import StupidQuestionsExperiments.OrdersAndFossils

/-!
# Named Classical and External Hypotheses

Every external theorem not currently in Mathlib v4.36.0 — including classical published
results (Bugeaud--Evertse quantitative Subspace Theorem, Vardy's NP-hardness of minimum
distance, Grenie--Molteni GRH Chebotarev bound, Stevenhagen's Redei symbol reciprocity)
and the December 11, 2026 OpenAI preprints (Dedekind GRH and the planar two-error
arithmetic tensor lower bound) — is recorded strictly as a `Prop` field inside a
structure here, NEVER as a Lean `axiom`.
-/

namespace StupidQuestionsExperiments

/-- Explicit `Prop` context for Theorem C(1) (Bugeaud--Evertse quantitative `p`-adic
Subspace Theorem [Theorem 5.1] applied to balanced-cut digit arrays of a fixed algebraic
irrational). -/
structure SubspaceBalancedCutContext where
  bad_scale_bound : Prop
  density_one_growth : bad_scale_bound → Prop
  h_subspace : bad_scale_bound
  h_density : density_one_growth h_subspace

/-- Explicit `Prop` context for Theorem D(1) (Vardy's NP-hardness of binary minimum
distance [1997] transferred via interleaved-round prime replication). -/
structure PrimeInventoryComplexityContext where
  vardy_min_dist_nphard : Prop
  min_index_basis_nphard : Prop
  h_reduction : vardy_min_dist_nphard → min_index_basis_nphard

/-- Explicit `Prop` context for Theorem E(1)--(2) (Stevenhagen Redei symbol reciprocity
and the Dedekind GRH input from OpenAI's December 11, 2026 preprint combined with
Grenie--Molteni Theorem 1.1). -/
structure RedeiGRHContext where
  stevenhagen_dihedral_fields : Prop
  dedekind_grh_slice_fields : Prop
  grenie_molteni_chebotarev : Prop
  online_typical_bit_bound : Prop
  two_prime_slice_realization : Prop
  h_typical : stevenhagen_dihedral_fields → dedekind_grh_slice_fields →
    grenie_molteni_chebotarev → online_typical_bit_bound
  h_two_prime : online_typical_bit_bound → two_prime_slice_realization

/-- Explicit `Prop` context for Theorem E(3) (OpenAI's December 11, 2026 planar
two-error arithmetic tensor lower bound applied to the three-terminal Gromov-radius
line placements verified unconditionally in `ScatteringAndOptics.lean`). -/
structure PlanarTwoErrorOpticsContext (V : Type*) where
  metric : PseudoMetricData V
  A : V
  B : V
  C : V
  liminf_cost_per_copy : Real
  log2_d : Real
  h_log2_d_pos : 0 < log2_d
  planar_two_error_lower_bound :
    (∀ v w : V,
      |threeTerminalPlacement metric A B C 0 v - threeTerminalPlacement metric A B C 0 w| +
      |threeTerminalPlacement metric A B C 1 v - threeTerminalPlacement metric A B C 1 w| +
      |threeTerminalPlacement metric A B C 2 v - threeTerminalPlacement metric A B C 2 w| ≤
        metric.D v w) →
    (threeTerminalPlacement metric A B C 0 A +
     threeTerminalPlacement metric A B C 1 B +
     threeTerminalPlacement metric A B C 2 C) * log2_d ≤ liminf_cost_per_copy

end StupidQuestionsExperiments
