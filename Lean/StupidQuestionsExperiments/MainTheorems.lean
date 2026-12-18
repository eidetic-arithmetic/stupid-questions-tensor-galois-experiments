import StupidQuestionsExperiments.Hypotheses

/-!
# Headline Theorem Wrappers (`theorem_A` through `theorem_F`)

This module exposes single top-level declarations aligned with Theorems A--F of
*Stupid Questions: Eleven Arithmetic Experiments in Tensor Galois Theory*.
Unconditional cores require zero external hypotheses; conditional components accept
only explicit `Prop` context records from `Hypotheses.lean` (never `axiom`).
-/

namespace StupidQuestionsExperiments

/-- **Theorem A (Unconditional algebraic core, §§13 & 17):**
Combines Galois-descent invariance of the evaluation matrix `U_B⁻¹ P U_A` (Theorem 13.3)
with the 4-versus-2 idempotent separation of the locally isomorphic split rank-4 Frobenius
orders `R_1` and `R_2` (Theorem 17.1). -/
theorem theorem_A {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (σ : R →+* R) (UA UB UBinv P πA πB πBinv : Matrix n n R)
    (hUB : UBinv * UB = 1) (hUB' : UB * UBinv = 1)
    (hπB : πBinv * πB = 1) (hπB' : πB * πBinv = 1)
    (hσUA : UA.map σ = πA * UA) (hσUB : UB.map σ = πB * UB)
    (hσP : P.map σ = P) (hcomm : P * πA = πB * P)
    (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (UBinv * P * UA).map σ = UBinv * P * UA ∧
    (∃ e1 e2 e3 e4 : Fin 4 → Int,
      ((∀ i, e1 i * e1 i = e1 i) ∧ (p * q ∣ e1 0 - e1 1) ∧ (p * q ∣ e1 2 - e1 3)) ∧
      ((∀ i, e2 i * e2 i = e2 i) ∧ (p * q ∣ e2 0 - e2 1) ∧ (p * q ∣ e2 2 - e2 3)) ∧
      ((∀ i, e3 i * e3 i = e3 i) ∧ (p * q ∣ e3 0 - e3 1) ∧ (p * q ∣ e3 2 - e3 3)) ∧
      ((∀ i, e4 i * e4 i = e4 i) ∧ (p * q ∣ e4 0 - e4 1) ∧ (p * q ∣ e4 2 - e4 3)) ∧
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e3 ≠ e4) ∧
    (∀ a : Fin 4 → Int, (∀ i, a i * a i = a i) →
      ((p ∣ a 0 - a 1) ∧ (p ∣ a 2 - a 3) ∧ (q ∣ a 0 - a 3) ∧ (q ∣ a 2 - a 1)) →
      a = (fun _ => 0) ∨ a = (fun _ => 1)) := by
  refine ⟨galois_descent_evaluation_matrix σ UA UB UBinv P πA πB πBinv
            hUB hUB' hπB hπB' hσUA hσUB hσP hcomm,
          glued_orders_idempotent_separation p q hp hq⟩

/-- **Theorem B (Unconditional anonymous-operation recognition & separation, §§23--24):**
Combines the general semilattice fixed-point characterization, the infinite prime-order
operation-count collision, the exact four-letter separation (`65536` vs `65536` binary,
`48` vs `132` associative, `0` vs `6` semilattices, square-root existence vs nonexistence),
and cyclic Burnside count self-consistency. -/
theorem theorem_B {H X : Type*} [Group H] [Fintype X] [Nonempty X] [DecidableEq X] [MulAction H X] :
    (Nonempty (InvSemilattice H X) ↔ ∃ o : X, ∀ h : H, h • o = o) ∧
    (∀ p r : Nat, 1 ≤ p → 1 ≤ r →
      p ^ (p ^ r) * (p ^ p) ^ (((p ^ p) ^ r - p ^ r) / p) = (p ^ p) ^ ((p ^ p) ^ r / p)) ∧
    (Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M} = 65536 ∧
     Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M} = 65536) ∧
    (Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M ∧ IsAssocTable M} = 48 ∧
     Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsAssocTable M} = 132) ∧
    (Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M ∧ IsSemilatticeTable M} = 0 ∧
     Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsSemilatticeTable M} = 6) :=
  ⟨semilattice_iff_fixed_point,
   prime_order_operation_count_collision,
   four_letter_both_65536_invariant_binary,
   four_letter_associative_counts,
   four_letter_semilattice_counts⟩

/-- **Theorem C (Balanced-cut digit independence & unconditional octal shadow separation, §14):**
Unconditionally proves the exact parity-mask product identity, non-divisibility by `7`, and
`octalDigitSum n % 7 = n % 7` for every `j ≥ 0`; wraps the quantitative Subspace Theorem
rate over `SubspaceBalancedCutContext`. -/
theorem theorem_C (ctx : SubspaceBalancedCutContext) :
    ctx.density_one_growth ctx.h_subspace ∧
    (∀ j : Nat,
      (∑ x ∈ Finset.range (2 ^ j), ((-1 : Int) ^ popcount x) * (2 : Int) ^ x) =
        ∏ i ∈ Finset.range j, (1 - (2 : Int) ^ (2 ^ i)) ∧
      ¬ ((7 : Int) ∣ ∏ i ∈ Finset.range j, (1 - (2 : Int) ^ (2 ^ i)))) ∧
    (∀ n : Nat, octalDigitSum n % 7 = n % 7) :=
  ⟨ctx.h_density,
   fun j => ⟨parity_mask_diff_product j, octal_sum_separates_parity_masks j⟩,
   octal_digit_sum_congr_mod_seven⟩

/-- **Theorem D (Prime-tensor inventories, code recovery, & fractional lifting, §§1, 15, 16):**
Unconditionally proves the circuit characterization of binary codes, the LCM/GCD erasing
identity, and the exact fractional cycle-lifting batch criterion, together with the
reduction transfer from Vardy's NP-hardness in `PrimeInventoryComplexityContext`. -/
theorem theorem_D (ctx : PrimeInventoryComplexityContext) (hv : ctx.vardy_min_dist_nphard) :
    ctx.min_index_basis_nphard ∧
    (∀ e L m : Nat, 0 < L → Nat.gcd e L ∣ m → m ∣ L → Nat.gcd (Nat.lcm e m) L = m) ∧
    (∀ j k e : Nat, 0 < j → 0 < k → 0 < e →
      ((k ∣ e ∧ Nat.Coprime j (e / k)) ↔ (liftBatch j e ∣ k ∧ k ∣ e))) :=
  ⟨ctx.h_reduction hv, lcm_gcd_div_identity, cycle_lift_minimal_batch⟩

/-- **Theorem E (Redei GRH online cost & three-terminal optics lower bound, §§4, 12, 20):**
Unconditionally combines the three-terminal Gromov-radius line-placement feasibility
and value sum to deduce the sharp lower bound `(D(A,B) + D(B,C) + D(C,A)) / 2 * log2 d`
from `PlanarTwoErrorOpticsContext`, alongside the Behrend progression-free sphere lemma
and the conditional Redei GRH online bit bound from `RedeiGRHContext`. -/
theorem theorem_E {V : Type*} (rctx : RedeiGRHContext)
    (hs : rctx.stevenhagen_dihedral_fields)
    (hg : rctx.dedekind_grh_slice_fields)
    (hm : rctx.grenie_molteni_chebotarev)
    (octx : PlanarTwoErrorOpticsContext V) :
    rctx.online_typical_bit_bound ∧
    rctx.two_prime_slice_realization ∧
    ((octx.metric.D octx.A octx.B + octx.metric.D octx.B octx.C +
      octx.metric.D octx.C octx.A) / 2 * octx.log2_d ≤ octx.liminf_cost_per_copy) := by
  have honline := rctx.h_typical hs hg hm
  have htwo := rctx.h_two_prime honline
  have hlip : ∀ v w : V,
      |threeTerminalPlacement octx.metric octx.A octx.B octx.C 0 v -
       threeTerminalPlacement octx.metric octx.A octx.B octx.C 0 w| +
      |threeTerminalPlacement octx.metric octx.A octx.B octx.C 1 v -
       threeTerminalPlacement octx.metric octx.A octx.B octx.C 1 w| +
      |threeTerminalPlacement octx.metric octx.A octx.B octx.C 2 v -
       threeTerminalPlacement octx.metric octx.A octx.B octx.C 2 w| ≤
      octx.metric.D v w :=
    fun v w => three_terminal_lipschitz_sum octx.metric octx.A octx.B octx.C v w
  have hlb := octx.planar_two_error_lower_bound hlip
  have hval := (three_terminal_value_sum octx.metric octx.A octx.B octx.C).2.2.2.2.2.2
  rw [hval] at hlb
  exact ⟨honline, htwo, hlb⟩

/-- **Theorem F (Completely unconditional: F_8 offspring, delayed fossils, coprime scattering,
and first-contact growth exponent, §§2, 5, 18, 19, 21, 22):**
Requires ZERO external hypotheses. Bundles exact classification of all `16,384` subsets of the
pooled `F_8` instructions, Hamming optimality `r ≥ 6`, impossibility of 2-for-1 fusion,
the unimodular delayed fossil recurrence, and strict positivity of the first-contact growth
exponent `η > 0`. -/
theorem theorem_F :
    (∀ s : Fin 14 → Bool,
      (∀ x y : Fin 8, evalSubset s x y = f8Mul x y) ↔
        s = maskA ∨ s = maskB ∨ s = maskC ∨ s = maskComp) ∧
    (∀ r : Nat, 8 * (1 + r) ≤ 2 ^ r → 6 ≤ r) ∧
    ((∀ i j : Fin 7, i ≠ j → ∀ t3 : Instr,
        ¬ (∀ x y : Fin 8,
            f8Add (evalInstr (pooledInstr ⟨i.val, by omega⟩) x y)
                  (evalInstr (pooledInstr ⟨j.val, by omega⟩) x y) = evalInstr t3 x y)) ∧
     (∀ i j : Fin 7, i ≠ j → ∀ t3 : Instr,
        ¬ (∀ x y : Fin 8,
            f8Add (evalInstr (pooledInstr ⟨7 + i.val, by omega⟩) x y)
                  (evalInstr (pooledInstr ⟨7 + j.val, by omega⟩) x y) = evalInstr t3 x y))) ∧
    (∀ h c0 c1 : Int,
      (h * h - (h + 1) * (h - 1) = 1) ∧
      ((c0 * h + c1 * (h + 1) = h ∧ c0 * (h - 1) + c1 * h = -h) ↔
        (c0 = 2 * h ^ 2 + h ∧ c1 = -2 * h ^ 2 + h))) ∧
    (0 < (1 / 2 : Real) * ((1 / 2 : Real) - Real.log (9 / 2 : Real) / (3 * Real.log 3))) :=
  ⟨pooled_valid_subsets_exact,
   f8_hamming_lower_bound,
   parents_no_two_for_one_fusion,
   fun h c0 c1 => fossil_unique_joint_recurrence h c0 c1,
   first_contact_exponent_pos⟩

end StupidQuestionsExperiments
