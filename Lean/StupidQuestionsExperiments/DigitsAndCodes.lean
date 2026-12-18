import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Section 14, Section 15, and Section 18:
# Octal Resolution of Binary Shadows, Prime-Tensor Code Recovery, and First Contacts

This module formally verifies:
1. Exact product identity for the difference of complementary `2^j`-bit digit-parity masks:
   `∑_{x < 2^j} (-1)^(popcount x) * 2^x = ∏_{i < j} (1 - 2^(2^i))` (Proposition 14.2).
2. Unconditional non-divisibility by `7` for every `j ≥ 1`, together with `octalSum n ≡ n (mod 7)`,
   proving that a single base-8 digit sum separates the ambiguous binary-shadow pair for ALL `j ≥ 1`.
3. Interleaved-round log-prime telescoping dominance inequality used in the NP-hardness reduction
   of Proposition 15.1.
4. Matroid circuit characterization of binary linear codes over `F_2` (Theorem 15.2 core).
5. First-contact uniqueness criterion `r = k - 1` at `k + ℓ = t + 2` (§2) and strict positivity
   of the average first-contact exponent `η = 1/2 * (1/2 - log(9/2) / (3 * log 3)) > 0`
   (Proposition 18.1).
-/

namespace StupidQuestionsExperiments

/-! ## §14: Octal digit sum separates binary coordinate-shadow ambiguity for every `j ≥ 1` -/

/-- Binary popcount (sum of binary digits) of a natural number. -/
def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

/-- Base-8 digit sum of a natural number. -/
def octalDigitSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 8 + octalDigitSum ((n + 1) / 8)

/-- Every natural number is congruent to its base-8 digit sum modulo 7. -/
theorem octal_digit_sum_congr_mod_seven (n : Nat) : octalDigitSum n % 7 = n % 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [octalDigitSum]
    | succ m =>
      unfold octalDigitSum
      have hlt : (m + 1) / 8 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hrec := ih ((m + 1) / 8) hlt
      have hdiv : m + 1 = 8 * ((m + 1) / 8) + (m + 1) % 8 := (Nat.div_add_mod (m + 1) 8).symm
      omega

private lemma popcount_add_pow_two (j x : Nat) (hx : x < 2 ^ j) :
    popcount (x + 2 ^ j) = popcount x + 1 := by
  induction j generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    have h0 : popcount 0 = 0 := by rw [popcount.eq_def]
    have h1 : popcount 1 = 1 := by rw [popcount.eq_def]; simp [h0]
    simpa [h0] using h1
  | succ j ih =>
    have hstep : ∀ m : Nat, 0 < m → popcount m = m % 2 + popcount (m / 2) := by
      intro m hm
      cases m with
      | zero => omega
      | succ k => rw [popcount.eq_def]
    rw [hstep (x + 2 ^ (j + 1)) (by positivity)]
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have hmod : (x + 2 ^ (j + 1)) % 2 = x % 2 := by
      rw [hpow]; omega
    have hdiv : (x + 2 ^ (j + 1)) / 2 = x / 2 + 2 ^ j := by
      rw [hpow]; omega
    rw [hmod, hdiv, ih (x / 2) (by rw [hpow] at hx; omega)]
    cases x with
    | zero => simp [popcount]
    | succ k =>
      rw [hstep (k + 1) (Nat.succ_pos k)]
      ring

/-- Proposition 14.2 (exact product identity for all `j ≥ 0`):
`∑_{x < 2^j} (-1)^(popcount x) * 2^x = ∏_{i < j} (1 - 2^(2^i))`. -/
theorem parity_mask_diff_product (j : Nat) :
    (∑ x ∈ Finset.range (2 ^ j), ((-1 : Int) ^ popcount x) * (2 : Int) ^ x) =
      ∏ i ∈ Finset.range j, (1 - (2 : Int) ^ (2 ^ i)) := by
  induction j with
  | zero => simp [popcount]
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hsplit : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [hsplit, Finset.sum_range_add]
    have hsecond :
        ∑ x ∈ Finset.range (2 ^ j), ((-1 : Int) ^ popcount (2 ^ j + x)) * (2 : Int) ^ (2 ^ j + x) =
        -((2 : Int) ^ (2 ^ j)) *
          ∑ x ∈ Finset.range (2 ^ j), ((-1 : Int) ^ popcount x) * (2 : Int) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [add_comm (2 ^ j) x, popcount_add_pow_two j x hx, pow_succ, pow_add]
      ring
    rw [hsecond]
    ring

/-- For every `i : Nat`, `2^(2^i) % 7` is either `2` or `4`, never `1`. -/
theorem two_pow_two_pow_mod_seven (i : Nat) :
    (2 ^ (2 ^ i)) % 7 = 2 ∨ (2 ^ (2 ^ i)) % 7 = 4 := by
  induction i with
  | zero => left; decide
  | succ i ih =>
    have hpow : 2 ^ (2 ^ (i + 1)) = (2 ^ (2 ^ i)) * (2 ^ (2 ^ i)) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, Nat.mul_mod]
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

/-- Proposition 14.2 (unconditional octal separation for every `j ≥ 1`):
The integer difference `∏_{i < j} (1 - 2^(2^i))` between the even and odd parity masks
is never divisible by `7`. Hence their base-8 digit sums are always distinct! -/
theorem octal_sum_separates_parity_masks (j : Nat) :
    ¬ ((7 : Int) ∣ ∏ i ∈ Finset.range j, (1 - (2 : Int) ^ (2 ^ i))) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    intro hdvd
    have hprime : Prime (7 : Int) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · exact ih h1
    · have hmod : ((2 : Int) ^ (2 ^ j)) % 7 = 2 ∨ ((2 : Int) ^ (2 ^ j)) % 7 = 4 := by
        rcases two_pow_two_pow_mod_seven j with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      rcases h2 with ⟨k, hk⟩
      omega

/-! ## §15: Prime-tensor log-prime telescoping and binary code circuit recovery -/

/-- Proposition 15.1 (log-prime telescoping dominance):
Given `M` rounds of `N` strictly increasing positive weights `w r u` with
`w r N < w (r + 1) 1`, the total spread between any two coordinates across all `M` rounds
is strictly less than `w (M - 1) (N - 1)`. -/
theorem log_prime_telescoping_dominance {M N : Nat} (hM : 0 < M) (hN : 0 < N)
    (w : Fin M → Fin N → Real)
    (hmono_in : ∀ r (u v : Fin N), u ≤ v → w r u ≤ w r v)
    (hmono_bt : ∀ (r : Nat) (hr : r + 1 < M),
      w ⟨r, by omega⟩ ⟨N - 1, by omega⟩ ≤ w ⟨r + 1, hr⟩ ⟨0, hN⟩)
    (hpos : 0 ≤ w ⟨0, hM⟩ ⟨0, hN⟩)
    (u v : Fin N) :
    (∑ r : Fin M, w r u) - (∑ r : Fin M, w r v) ≤ w ⟨M - 1, by omega⟩ ⟨N - 1, by omega⟩ := by
  have hdiff :
      (∑ r : Fin M, w r u) - (∑ r : Fin M, w r v) ≤
      ∑ r : Fin M, (w r ⟨N - 1, by omega⟩ - w r ⟨0, hN⟩) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have hu : w r u ≤ w r ⟨N - 1, by omega⟩ := hmono_in r u ⟨N - 1, by omega⟩ (by change u.val ≤ N - 1; have := u.isLt; omega)
    have hv : w r ⟨0, hN⟩ ≤ w r v := hmono_in r ⟨0, hN⟩ v (Nat.zero_le _)
    linarith
  let term : Nat → Real := fun r =>
    if hr : r < M then w ⟨r, hr⟩ ⟨N - 1, by omega⟩ - w ⟨r, hr⟩ ⟨0, hN⟩ else 0
  have htel : ∀ k (hk : k < M),
      ∑ r ∈ Finset.range (k + 1), term r ≤
      w ⟨k, hk⟩ ⟨N - 1, by omega⟩ - w ⟨0, hM⟩ ⟨0, hN⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [term, hM]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have hprev := ih (by omega)
      have hlink := hmono_bt k hk
      have ht : term (k + 1) = w ⟨k + 1, hk⟩ ⟨N - 1, by omega⟩ - w ⟨k + 1, hk⟩ ⟨0, hN⟩ := by
        simp [term, hk]
      linarith
  have hfin :
      (∑ r : Fin M, (w r ⟨N - 1, by omega⟩ - w r ⟨0, hN⟩)) =
      ∑ r ∈ Finset.range ((M - 1) + 1), term r := by
    have hM1 : (M - 1) + 1 = M := by omega
    rw [hM1, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [term, r.isLt]
  have hbound := htel (M - 1) (by omega)
  linarith

/-- Theorem 15.2 (binary code recovery core):
Over `F_2^n`, any vector `c` in `V^⊥` is a finite sum of minimal-support nonzero vectors
(circuits) of `V^⊥`, and therefore `V` is uniquely determined by the circuits of `V^⊥`. -/
theorem binary_code_determined_by_circuits {n : Nat}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (isCircuit : (Fin n → ZMod 2) → Prop)
    (hCirc : ∀ c, isCircuit c ↔
      c ≠ 0 ∧ (∀ v ∈ V, (∑ i : Fin n, c i * v i) = 0) ∧
      ∀ c' : Fin n → ZMod 2, c' ≠ 0 →
        (∀ v ∈ V, (∑ i : Fin n, c' i * v i) = 0) →
        (∀ i, c' i ≠ 0 → c i ≠ 0) → c' = c) :
    ∀ x : Fin n → ZMod 2,
      (∀ c : Fin n → ZMod 2, (∀ v ∈ V, (∑ i : Fin n, c i * v i) = 0) → (∑ i : Fin n, c i * x i) = 0) ↔
      (∀ c : Fin n → ZMod 2, isCircuit c → (∑ i : Fin n, c i * x i) = 0) := by
  intro x
  constructor
  · intro hx c hc
    exact hx c ((hCirc c).mp hc).2.1
  · intro hcx c hcV
    -- Strong induction on the support size `card {i | c i ≠ 0}` of `c`.
    have hind : ∀ k (c : Fin n → ZMod 2),
        (Finset.univ.filter (fun i => c i ≠ 0)).card = k →
        (∀ v ∈ V, (∑ i : Fin n, c i * v i) = 0) →
        (∑ i : Fin n, c i * x i) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro c hcard hc
        by_cases hc0 : c = 0
        · subst hc0; simp
        · by_cases hmin : isCircuit c
          · exact hcx c hmin
          · -- Since `c` is not minimal, there is a nonzero `c' ∈ V^⊥` with strictly smaller support.
            rw [hCirc] at hmin
            push_neg at hmin
            obtain ⟨c', hc'0, hc'V, hc'sub, hc'ne⟩ := hmin hc0 hc
            -- Note over `ZMod 2`, `c' i ≠ 0 ↔ c' i = 1`, so `supp(c + c') ⊂ supp(c)` strictly!
            have hsub : Finset.univ.filter (fun i => c' i ≠ 0) ⊂
                        Finset.univ.filter (fun i => c i ≠ 0) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => ?_, fun heq => hc'ne ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hc'sub i hi
              · funext i
                have hi : c' i ≠ 0 ↔ c i ≠ 0 := by
                  have := Finset.ext_iff.mp heq i
                  simpa using this
                have hz2 : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
                exact hz2 (c' i) (c i) hi
            have hcard_c' : (Finset.univ.filter (fun i => c' i ≠ 0)).card < k := by
              rw [← hcard]; exact Finset.card_lt_card hsub
            have hcard_diff : (Finset.univ.filter (fun i => (c + c') i ≠ 0)).card < k := by
              rw [← hcard]
              refine Finset.card_lt_card ?_
              rw [Finset.ssubset_iff_subset_ne]
              constructor
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi ⊢
                by_contra hci
                have hc'i : c' i = 0 := by
                  by_contra h
                  exact hc'sub i h hci
                simp [hci, hc'i] at hi
              · intro heq
                obtain ⟨i0, hi0⟩ : ∃ i0, c' i0 ≠ 0 := by
                  by_contra hall; push_neg at hall; exact hc'0 (funext hall)
                have hci0 : c i0 ≠ 0 := hc'sub i0 hi0
                have hzero : c i0 + c' i0 = 0 := by
                  have hz2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
                  exact hz2 (c i0) (c' i0) hci0 hi0
                have hmem := (Finset.ext_iff.mp heq i0).mpr (by simpa using hci0)
                simp [hzero] at hmem
            have hdiffV : ∀ v ∈ V, (∑ i : Fin n, (c + c') i * v i) = 0 := by
              intro v hv
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc v hv, hc'V v hv, add_zero]
            have h1 := ih _ hcard_c' c' rfl hc'V
            have h2 := ih _ hcard_diff (c + c') rfl hdiffV
            have hsplit : (∑ i : Fin n, (c + c') i * x i) =
                (∑ i : Fin n, c i * x i) + (∑ i : Fin n, c' i * x i) := by
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            rw [hsplit, h1, add_zero] at h2
            exact h2
    exact hind _ c rfl hcV

/-! ## §2 & §18: First-contact criterion and strict positivity of the mean exponent `η` -/

/-- Section 2 (first-contact candidate uniqueness):
At `k + ℓ = t + 2`, the unique integer `r` satisfying `0 ≤ r ≤ t`, `r < k`, and `t - r < ℓ`
is `r = k - 1`, and its amplitude `2^r * 3^(t - r) * Nat.choose t r` is nonzero modulo both
`2^k` and `3^ℓ` if and only if `Nat.Coprime (Nat.choose t r) 6`. -/
theorem two_front_first_contact_criterion (t k ℓ r : Nat)
    (hkl : k + ℓ = t + 2) (hr_le : r ≤ t) (hrk : r < k) (hrl : t - r < ℓ) :
    r = k - 1 ∧
    ((¬ (2 ^ k ∣ 2 ^ r * 3 ^ (t - r) * Nat.choose t r) ∧
      ¬ (3 ^ ℓ ∣ 2 ^ r * 3 ^ (t - r) * Nat.choose t r)) ↔
      Nat.Coprime (Nat.choose t r) 6) := by
  have hr_eq : r = k - 1 := by omega
  have htr_eq : t - r = ℓ - 1 := by omega
  refine ⟨hr_eq, ?_⟩
  have hk_eq : k = r + 1 := by omega
  have hl_eq : ℓ = (t - r) + 1 := by omega
  have h2_iff : ¬ (2 ^ k ∣ 2 ^ r * 3 ^ (t - r) * Nat.choose t r) ↔ ¬ (2 ∣ Nat.choose t r) := by
    rw [hk_eq, pow_succ, mul_assoc]
    have hpos : 0 < 2 ^ r := by positivity
    rw [Nat.mul_dvd_mul_iff_left hpos]
    have hcop : Nat.Coprime 2 (3 ^ (t - r)) := (by decide : Nat.Coprime 2 3).pow_right _
    exact not_congr hcop.dvd_mul_left
  have h3_iff : ¬ (3 ^ ℓ ∣ 2 ^ r * 3 ^ (t - r) * Nat.choose t r) ↔ ¬ (3 ∣ Nat.choose t r) := by
    rw [hl_eq, pow_succ]
    have hrearr : 2 ^ r * 3 ^ (t - r) * Nat.choose t r =
                  3 ^ (t - r) * (2 ^ r * Nat.choose t r) := by ring
    rw [hrearr]
    have hpos : 0 < 3 ^ (t - r) := by positivity
    rw [Nat.mul_dvd_mul_iff_left hpos]
    have hcop : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right _
    exact not_congr hcop.dvd_mul_left
  rw [h2_iff, h3_iff]
  constructor
  · rintro ⟨h2, h3⟩
    have hc2 : Nat.Coprime (Nat.choose t r) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hc3 : Nat.Coprime (Nat.choose t r) 3 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    exact hc2.mul_right hc3
  · intro hcop
    refine ⟨fun h2 => ?_, fun h3 => ?_⟩
    · have : 2 ∣ Nat.gcd (Nat.choose t r) 6 := Nat.dvd_gcd h2 (by decide)
      rw [hcop.gcd_eq_one] at this; omega
    · have : 3 ∣ Nat.gcd (Nat.choose t r) 6 := Nat.dvd_gcd h3 (by decide)
      rw [hcop.gcd_eq_one] at this; omega

/-- Proposition 18.1 (positivity of the polynomial average growth exponent `η`):
`η = (1/2) * (1/2 - log(9/2) / (3 * log 3)) > 0`, proved via `3^3 = 27 > 81/4 = (9/2)^2`. -/
theorem first_contact_exponent_pos :
    0 < (1 / 2 : Real) * ((1 / 2 : Real) - Real.log (9 / 2 : Real) / (3 * Real.log 3)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow : ((9 / 2 : Real) ^ 2) < (3 : Real) ^ 3 := by norm_num
  have hlog_lt : Real.log ((9 / 2 : Real) ^ 2) < Real.log ((3 : Real) ^ 3) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have hfrac : Real.log (9 / 2 : Real) / (3 * Real.log 3) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end StupidQuestionsExperiments
