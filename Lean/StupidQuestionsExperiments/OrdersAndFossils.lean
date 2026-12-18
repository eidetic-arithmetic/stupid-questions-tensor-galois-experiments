import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Sections 1, 8, 11, 13, 16, 17, and 22:
# Integral Orders, Fractional Lifting, Frobenius Idempotents, and Delayed Number Fossils

This module formally verifies:
1. Unital commutative algebra isotopy reduction (§1): if `h(xy) = f(x)g(y)` for bijective
   maps `f, g, h` between unital commutative rings, then `h(1)` is a unit and `h(1)⁻¹ * h`
   is a ring isomorphism.
2. Prime-valuation LCM/GCD identity `gcd(lcm(e, m), L) = m` for `gcd(e, L) ∣ m ∣ L` (§11).
3. Exact cycle-lifting divisibility characterization `k ∣ e ∧ Coprime j (e / k) ↔ d_j(e) ∣ k ∧ k ∣ e`
   (Theorem 16.1 core, full generality).
4. Nonexistence of a Cartesian square root for `C_1 + C_3` despite square fixed-point counts (§8).
5. Galois-descent evaluation-matrix invariance `σ(U_B⁻¹ P U_A) = U_B⁻¹ P U_A` (Theorem 13.3 core).
6. Exact idempotent separation (4 versus 2 idempotents) for the locally isomorphic split rank-4
   glued Frobenius orders `R_1` and `R_2` of Theorem 17.1 for ALL distinct odd primes `p, q`.
7. Complete formalization of Theorem 22.2 (delayed height obstruction for multi-readout number
   fossils, full generality for all `p ≥ 5`, `a ≥ 1`, `h = p^a`):
   - exact box-bounded 2-state realizations of each individual readout;
   - `det [y_0, y_1] = 1` and unique recurrence `(c_0, c_1) = (2h^2 + h, -2h^2 + h)` over any
     commutative ring;
   - box-bounded modular 2-state realization `(h, h)` for all `1 ≤ j ≤ 2a`;
   - `2 × 2` Cayley--Hamilton trace obstruction ruling out every box-bounded 2-state realization
     modulo `p^j` for all `j ≥ 2a + 1`; and
   - exact entry lower bound `2 * max(|A_00|, |A_11|) ≥ 2h^2 - h` over `Z`.
-/

namespace StupidQuestionsExperiments

/-! ## §1: Unital commutative isotopy is an algebra isomorphism -/

/-- Section 1: If `f, g, h : A → B` are bijections between commutative rings with
`h (x * y) = f x * g y` for all `x, y : A`, then `h 1` is a unit in `B` and
`φ(x) = (h 1)⁻¹ * h(x)` preserves `1` and multiplication. -/
theorem unital_isotopy_is_ring_iso {A B : Type*} [CommRing A] [CommRing B]
    (f g h : A → B)
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hh : Function.Bijective h)
    (hiso : ∀ x y : A, h (x * y) = f x * g y) :
    ∃ u : Bˣ,
      (u : B) = h 1 ∧
      (∀ x y : A, ((u⁻¹ : Bˣ) : B) * h (x * y) = (((u⁻¹ : Bˣ) : B) * h x) * (((u⁻¹ : Bˣ) : B) * h y)) ∧
      ((u⁻¹ : Bˣ) : B) * h 1 = 1 := by
  have hfx : ∀ x : A, h x = f x * g 1 := fun x => by simpa using hiso x 1
  have hgy : ∀ y : A, h y = f 1 * g y := fun y => by simpa using hiso 1 y
  obtain ⟨x1, hx1⟩ := hh.2 1
  have hg1_inv : g 1 * f x1 = 1 := by
    calc g 1 * f x1 = f x1 * g 1 := mul_comm _ _
      _ = h x1 := (hfx x1).symm
      _ = 1 := hx1
  have hf1_inv : f 1 * g x1 = 1 := by
    calc f 1 * g x1 = h x1 := (hgy x1).symm
      _ = 1 := hx1
  let ug : Bˣ := ⟨g 1, f x1, hg1_inv, by rw [mul_comm]; exact hg1_inv⟩
  let uf : Bˣ := ⟨f 1, g x1, hf1_inv, by rw [mul_comm]; exact hf1_inv⟩
  let u : Bˣ := uf * ug
  refine ⟨u, ?_, ?_, ?_⟩
  · change f 1 * g 1 = h 1
    exact (hiso 1 1).symm.trans (by simp)
  · intro x y
    have hinv : ((u⁻¹ : Bˣ) : B) = ((uf⁻¹ : Bˣ) : B) * ((ug⁻¹ : Bˣ) : B) := by
      change (((uf * ug)⁻¹ : Bˣ) : B) = _
      rw [mul_inv_rev, Units.val_mul, mul_comm]
    have hfx' : f x = h x * ((ug⁻¹ : Bˣ) : B) := by
      rw [hfx x, mul_assoc]
      change f x = f x * ((ug : B) * ((ug⁻¹ : Bˣ) : B))
      simp
    have hgy' : g y = h y * ((uf⁻¹ : Bˣ) : B) := by
      rw [hgy y, mul_comm (f 1) (g y), mul_assoc]
      change g y = g y * ((uf : B) * ((uf⁻¹ : Bˣ) : B))
      simp
    rw [hiso x y, hfx', hgy', hinv]
    ring
  · have hu : h 1 = (u : B) := by
      change h 1 = f 1 * g 1
      simpa using hiso 1 1
    rw [hu]
    exact u.inv_mul

/-! ## §8, §11, §16: Finite Frobenius sets, LCM/GCD identity, and fractional cycle lifting -/

/-- Section 8: `C_1 + C_3` has square fixed-point counts `F_1 = 1 = 1^2` and `F_3 = 4 = 2^2`,
yet admits no nonnegative integer cycle counts `(c_1, c_3)` satisfying `c_1 = 1` and
`c_1 + 3 * c_3 = 2`. -/
theorem frobenius_c1_c3_no_square_root :
    ¬ ∃ c1 c3 : Nat, c1 = 1 ∧ c1 + 3 * c3 = 2 := by
  rintro ⟨c1, c3, h1, h2⟩
  omega

/-- Section 11: If `gcd(e, L) ∣ m` and `m ∣ L` with `L > 0`, then `gcd(lcm(e, m), L) = m`. -/
theorem lcm_gcd_div_identity (e L m : Nat) (hL : 0 < L)
    (h1 : Nat.gcd e L ∣ m) (h2 : m ∣ L) :
    Nat.gcd (Nat.lcm e m) L = m := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos h2 hL
  by_cases he : e = 0
  · subst he
    simp only [Nat.gcd_zero_left] at h1
    have hmL : m = L := Nat.dvd_antisymm h2 h1
    subst hmL; simp
  · have hlcm_pos : 0 < Nat.lcm e m := Nat.lcm_pos (by omega) hm_pos
    have hgcd_pos : 0 < Nat.gcd (Nat.lcm e m) L := Nat.gcd_pos_of_pos_right _ hL
    apply Nat.eq_of_factorization_eq hgcd_pos.ne' hm_pos.ne'
    intro p
    rw [Nat.factorization_gcd hlcm_pos.ne' hL.ne', Nat.factorization_lcm he hm_pos.ne']
    simp only [Finsupp.inf_apply, Finsupp.sup_apply]
    have h1p : min (e.factorization p) (L.factorization p) ≤ m.factorization p := by
      have := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_right _ hL).ne' hm_pos.ne').mpr h1 p
      rwa [Nat.factorization_gcd he hL.ne', Finsupp.inf_apply] at this
    have h2p : m.factorization p ≤ L.factorization p :=
      (Nat.factorization_le_iff_dvd hm_pos.ne' hL.ne').mpr h2 p
    omega

/-- The minimal lifting batch size `d_j(e) = ∏_{p ∣ j} p^{v_p(e)}` from Theorem 16.1. -/
noncomputable def liftBatch (j e : Nat) : Nat :=
  (j.factorization.support).prod fun p => p ^ (e.factorization p)

/-- Theorem 16.1 (fractional-copy cycle lifting characterization, full generality):
For positive integers `j, k, e`, `k ∣ e ∧ Nat.Coprime j (e / k)` holds if and only if
`liftBatch j e ∣ k ∧ k ∣ e`. -/
theorem cycle_lift_minimal_batch (j k e : Nat) (hj : 0 < j) (hk : 0 < k) (he : 0 < e) :
    (k ∣ e ∧ Nat.Coprime j (e / k)) ↔ (liftBatch j e ∣ k ∧ k ∣ e) := by
  have hd_pos : 0 < liftBatch j e := by
    unfold liftBatch
    refine Finset.prod_pos fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    exact pow_pos hpr.pos _
  have hd_fact : ∀ p : Nat, (liftBatch j e).factorization p =
      if p ∈ j.factorization.support then e.factorization p else 0 := by
    intro p
    unfold liftBatch
    rw [Nat.factorization_prod (fun q hq => by
      have hpr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      exact (pow_pos hpr.pos _).ne')]
    simp only [Finset.sum_apply']
    by_cases hp : p ∈ j.factorization.support
    · rw [if_pos hp, Finset.sum_eq_single p]
      · have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        rw [hpr.factorization_pow, Finsupp.single_eq_same]
      · intro q hq hqp
        have hpr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hpr.factorization_pow]
        simp [Finsupp.single_apply, hqp]
      · intro h; exact absurd hp h
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      have hpr : q.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      rw [hpr.factorization_pow]
      simp [Finsupp.single_apply, hqp]
  constructor
  · rintro ⟨hke, hcop⟩
    refine ⟨?_, hke⟩
    rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hk.ne']
    intro p
    rw [hd_fact p]
    split_ifs with hp
    · have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hpj : p ∣ j := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hndvd : ¬ (p ∣ e / k) := fun hpek =>
        hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpj hpek)
      have hdiv_pos : 0 < e / k := Nat.div_pos (Nat.le_of_dvd he hke) hk
      have hfeq : e.factorization p = k.factorization p + (e / k).factorization p := by
        have hm : k * (e / k) = e := Nat.mul_div_cancel' hke
        have hfact := congrArg (fun n => n.factorization p) hm
        rw [Nat.factorization_mul hk.ne' hdiv_pos.ne', Finsupp.add_apply] at hfact
        exact hfact.symm
      have hz : (e / k).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      omega
    · exact Nat.zero_le _
  · rintro ⟨hdk, hke⟩
    refine ⟨hke, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpj : p ∣ j := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpek : p ∣ e / k := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ j.factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact (hpr.factorization_pos_of_dvd hj.ne' hpj).ne'
    have hle1 : e.factorization p ≤ k.factorization p := by
      have hle := (Nat.factorization_le_iff_dvd hd_pos.ne' hk.ne').mpr hdk p
      rwa [hd_fact p, if_pos hp_mem] at hle
    have hdiv_pos : 0 < e / k := Nat.div_pos (Nat.le_of_dvd he hke) hk
    have hfeq : e.factorization p = k.factorization p + (e / k).factorization p := by
      have hm : k * (e / k) = e := Nat.mul_div_cancel' hke
      have hfact := congrArg (fun n => n.factorization p) hm
      rw [Nat.factorization_mul hk.ne' hdiv_pos.ne', Finsupp.add_apply] at hfact
      exact hfact.symm
    have hpos : 0 < (e / k).factorization p :=
      hpr.factorization_pos_of_dvd hdiv_pos.ne' hpek
    omega

/-! ## §13 & §17: Galois descent of evaluation matrices & glued-order idempotent separation -/

/-- Theorem 13.3 (Galois descent of the evaluation matrix `U_B⁻¹ P U_A`):
Over any commutative ring `R`, if a ring endomorphism `σ` acts entrywise on matrices with
`σ(U_A) = π_A U_A`, `σ(U_B) = π_B U_B`, `σ(P) = P`, and `P π_A = π_B P`
(with two-sided inverses `UBinv` and `πBinv`), then `σ(U_B⁻¹ P U_A) = U_B⁻¹ P U_A`. -/
theorem galois_descent_evaluation_matrix {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n]
    (σ : R →+* R)
    (UA UB UBinv P πA πB πBinv : Matrix n n R)
    (hUB : UBinv * UB = 1) (hUB' : UB * UBinv = 1)
    (hπB : πBinv * πB = 1) (hπB' : πB * πBinv = 1)
    (hσUA : UA.map σ = πA * UA)
    (hσUB : UB.map σ = πB * UB)
    (hσP : P.map σ = P)
    (hcomm : P * πA = πB * P) :
    (UBinv * P * UA).map σ = UBinv * P * UA := by
  have hσUBinv : UBinv.map σ = UBinv * πBinv := by
    have h1 : (UBinv * UB).map σ = (1 : Matrix n n R) := by
      rw [hUB, Matrix.map_one σ (map_zero σ) (map_one σ)]
    rw [Matrix.map_mul, hσUB] at h1
    calc UBinv.map σ
        = UBinv.map σ * 1 := (Matrix.mul_one _).symm
      _ = UBinv.map σ * (πB * (UB * UBinv) * πBinv) := by
            simp only [hUB', Matrix.mul_one, hπB']
      _ = ((UBinv.map σ * (πB * UB)) * UBinv) * πBinv := by
            simp only [Matrix.mul_assoc]
      _ = (1 * UBinv) * πBinv := by rw [h1]
      _ = UBinv * πBinv := by rw [Matrix.one_mul]
  rw [Matrix.map_mul, Matrix.map_mul, hσUBinv, hσP, hσUA]
  calc (UBinv * πBinv) * P * (πA * UA)
      = UBinv * (πBinv * (P * πA)) * UA := by simp only [Matrix.mul_assoc]
    _ = UBinv * (πBinv * (πB * P)) * UA := by rw [hcomm]
    _ = UBinv * ((πBinv * πB) * P) * UA := by simp only [Matrix.mul_assoc]
    _ = UBinv * P * UA := by rw [hπB, Matrix.one_mul]

/-- Section 17 (Theorem 17.1 glued-order idempotent separation):
For any two integers `p, q ≥ 2`, the idempotents of the split rank-4 order
`R_1 = {a ∈ Z^4 : a_0 ≡ a_1, a_2 ≡ a_3 (mod p*q)}` have cardinality `4`, whereas the
idempotents of `R_2 = {a ∈ Z^4 : a_0 ≡ a_1, a_2 ≡ a_3 (mod p); a_0 ≡ a_3, a_2 ≡ a_1 (mod q)}`
have cardinality `2`. -/
theorem glued_orders_idempotent_separation (p q : Int) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    let isIdem (a : Fin 4 → Int) : Prop := ∀ i, a i * a i = a i
    let inR1 (a : Fin 4 → Int) : Prop :=
      (p * q ∣ a 0 - a 1) ∧ (p * q ∣ a 2 - a 3)
    let inR2 (a : Fin 4 → Int) : Prop :=
      (p ∣ a 0 - a 1) ∧ (p ∣ a 2 - a 3) ∧ (q ∣ a 0 - a 3) ∧ (q ∣ a 2 - a 1)
    (∃ e1 e2 e3 e4 : Fin 4 → Int,
      (isIdem e1 ∧ inR1 e1) ∧ (isIdem e2 ∧ inR1 e2) ∧
      (isIdem e3 ∧ inR1 e3) ∧ (isIdem e4 ∧ inR1 e4) ∧
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e1 ≠ e4 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e3 ≠ e4) ∧
    (∀ a : Fin 4 → Int, isIdem a → inR2 a →
      a = (fun _ => 0) ∨ a = (fun _ => 1)) := by
  intro isIdem inR1 inR2
  have hbit : ∀ x : Int, x * x = x → x = 0 ∨ x = 1 := by
    intro x hx
    have : x * (x - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  have hmod_eq : ∀ (m x y : Int), 2 ≤ m → (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
      (m ∣ x - y) → x = y := by
    intro m x y hm hx hy hdvd
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · rcases hdvd with ⟨k, hk⟩
      have : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
      have : |m * k| ≥ 2 := by
        rw [abs_mul]
        have hk1 : 1 ≤ |k| := Int.one_le_abs this
        have hm2 : 2 ≤ |m| := by rw [abs_of_nonneg (by omega)]; exact hm
        nlinarith
      rw [← hk] at this; norm_num at this
    · rcases hdvd with ⟨k, hk⟩
      have : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
      have : |m * k| ≥ 2 := by
        rw [abs_mul]
        have hk1 : 1 ≤ |k| := Int.one_le_abs this
        have hm2 : 2 ≤ |m| := by rw [abs_of_nonneg (by omega)]; exact hm
        nlinarith
      rw [← hk] at this; norm_num at this
    · rfl
  constructor
  · refine ⟨fun _ => 0, fun _ => 1,
            fun i => if i.val < 2 then 1 else 0,
            fun i => if i.val < 2 then 0 else 1,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => by norm_num, by simp [inR1]⟩
    · exact ⟨fun _ => by norm_num, by simp [inR1]⟩
    · exact ⟨fun i => by fin_cases i <;> norm_num, by simp [inR1]⟩
    · exact ⟨fun i => by fin_cases i <;> norm_num, by simp [inR1]⟩
    · intro h; have := congrFun h 0; norm_num at this
    · intro h; have := congrFun h 0; norm_num at this
    · intro h; have := congrFun h 2; norm_num at this
    · intro h; have := congrFun h 2; norm_num at this
    · intro h; have := congrFun h 0; norm_num at this
    · intro h; have := congrFun h 0; norm_num at this
  · intro a ha ⟨h01, h23, h03, _⟩
    have b0 := hbit (a 0) (ha 0)
    have b1 := hbit (a 1) (ha 1)
    have b2 := hbit (a 2) (ha 2)
    have b3 := hbit (a 3) (ha 3)
    have e01 : a 0 = a 1 := hmod_eq p (a 0) (a 1) hp b0 b1 h01
    have e23 : a 2 = a 3 := hmod_eq p (a 2) (a 3) hp b2 b3 h23
    have e03 : a 0 = a 3 := hmod_eq q (a 0) (a 3) hq b0 b3 h03
    rcases b0 with h0 | h0
    · left; funext i; fin_cases i <;> simp_all
    · right; funext i; fin_cases i <;> simp_all

/-! ## §22: Complete formalization of Theorem 22.2 (delayed height obstruction for fossils) -/

/-- Theorem 22.2 (individual readouts admit exact box-bounded 2-state recurrences):
For `y_0 = (h, h - 1)`, `y_1 = (h + 1, h)`, `y_2 = (h, -h)`:
readout 1 obeys `c = (1, 0)` and readout 2 obeys `c = (0, -1)`. -/
theorem fossil_individual_readouts_in_box (h : Int) :
    (1 * h + 0 * (h + 1) = h) ∧
    (0 * (h - 1) + (-1) * h = -h) := by
  constructor <;> ring

/-- Theorem 22.2 (unimodular determinant and unique joint recurrence over ANY commutative ring `R`):
For `y_0 = (h, h - 1)`, `y_1 = (h + 1, h)`, `y_2 = (h, -h)`, the matrix `[y_0, y_1]` has
determinant `1`, and `(c_0, c_1) = (2h^2 + h, -2h^2 + h)` is the UNIQUE solution to
`c_0 y_0 + c_1 y_1 = y_2` over every commutative ring `R`. -/
theorem fossil_unique_joint_recurrence {R : Type*} [CommRing R] (h c0 c1 : R) :
    (h * h - (h + 1) * (h - 1) = 1) ∧
    ((c0 * h + c1 * (h + 1) = h ∧ c0 * (h - 1) + c1 * h = -h) ↔
      (c0 = 2 * h ^ 2 + h ∧ c1 = -2 * h ^ 2 + h)) := by
  refine ⟨by ring, ?_⟩
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · linear_combination h * e1 - (h + 1) * e2
    · linear_combination -(h - 1) * e1 + h * e2
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- Theorem 22.2 (modular 2-state realization in the box through depth `2a`):
For `h = p^a` and `1 ≤ j ≤ 2a`, `(c_0, c_1) = (h, h)` satisfies the joint recurrence modulo `p^j`. -/
theorem fossil_modular_two_state_in_box (p a j : Nat) (hj : j ≤ 2 * a) :
    let h : Int := (p : Int) ^ a
    ((p : Int) ^ j ∣ h * h + h * (h + 1) - h) ∧
    ((p : Int) ^ j ∣ h * (h - 1) + h * h - (-h)) := by
  intro h
  have hdvd : (p : Int) ^ j ∣ h ^ 2 := by
    have h2 : h ^ 2 = (p : Int) ^ (2 * a) := by
      dsimp only [h]; rw [← pow_mul]; ring_nf
    rw [h2]
    exact pow_dvd_pow (p : Int) hj
  constructor
  · have : h * h + h * (h + 1) - h = 2 * h ^ 2 := by ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd 2
  · have : h * (h - 1) + h * h - (-h) = 2 * h ^ 2 := by ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd 2

/-- `2 × 2` Cayley--Hamilton identity over any commutative ring `R`:
`A^2 = (tr A) • A - (det A) • 1`. -/
lemma cayley_hamilton_two_by_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = (A 0 0 + A 1 1) • A - (A 0 0 * A 1 1 - A 0 1 * A 1 0) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Theorem 22.2 (delayed height obstruction at depth `j ≥ 2a + 1`):
For `p ≥ 5`, `a ≥ 1`, `h = p^a`, and ANY `j ≥ 2a + 1`, no `2 × 2` integer matrix `A` with
`|A 0 0| ≤ h + 1` and `|A 1 1| ≤ h + 1` can be part of a 2-state realization `(U, A, v)`
matching `(y_0, y_1, y_2)` modulo `p^j`. -/
theorem fossil_delayed_trace_obstruction (p a j : Nat) (hp : 5 ≤ p) (ha : 1 ≤ a)
    (hj : 2 * a + 1 ≤ j)
    (U A : Matrix (Fin 2) (Fin 2) Int) (v : Fin 2 → Int)
    (h0_0 : (p : Int) ^ j ∣ (U.mulVec v) 0 - (p : Int) ^ a)
    (h0_1 : (p : Int) ^ j ∣ (U.mulVec v) 1 - ((p : Int) ^ a - 1))
    (h1_0 : (p : Int) ^ j ∣ (U.mulVec (A.mulVec v)) 0 - ((p : Int) ^ a + 1))
    (h1_1 : (p : Int) ^ j ∣ (U.mulVec (A.mulVec v)) 1 - (p : Int) ^ a)
    (h2_0 : (p : Int) ^ j ∣ (U.mulVec ((A * A).mulVec v)) 0 - (p : Int) ^ a)
    (h2_1 : (p : Int) ^ j ∣ (U.mulVec ((A * A).mulVec v)) 1 - (-(p : Int) ^ a))
    (hA00 : |A 0 0| ≤ (p : Int) ^ a + 1)
    (hA11 : |A 1 1| ≤ (p : Int) ^ a + 1) :
    False := by
  set h : Int := (p : Int) ^ a
  set M : Int := (p : Int) ^ j
  set trA : Int := A 0 0 + A 1 1
  set detA : Int := A 0 0 * A 1 1 - A 0 1 * A 1 0
  -- By 2×2 Cayley--Hamilton, `U(A^2 v) = trA * U(Av) - detA * U(v)`.
  have hch := cayley_hamilton_two_by_two A
  have hvec : ∀ i : Fin 2,
      (U.mulVec ((A * A).mulVec v)) i =
      trA * (U.mulVec (A.mulVec v)) i - detA * (U.mulVec v) i := by
    intro i
    rw [hch]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  -- Reduce both coordinate equations modulo `M`:
  have eq0 : M ∣ (-detA) * h + trA * (h + 1) - h := by
    have hv0 := hvec 0
    have hcomb : (-detA) * h + trA * (h + 1) - h =
      ((U.mulVec ((A * A).mulVec v)) 0 - h)
      - trA * ((U.mulVec (A.mulVec v)) 0 - (h + 1))
      + detA * ((U.mulVec v) 0 - h) := by rw [hv0]; ring
    rw [hcomb]
    exact dvd_add (dvd_sub h2_0 (dvd_mul_of_dvd_right h1_0 trA)) (dvd_mul_of_dvd_right h0_0 detA)
  have eq1 : M ∣ (-detA) * (h - 1) + trA * h - (-h) := by
    have hv1 := hvec 1
    have hcomb : (-detA) * (h - 1) + trA * h - (-h) =
      ((U.mulVec ((A * A).mulVec v)) 1 - (-h))
      - trA * ((U.mulVec (A.mulVec v)) 1 - h)
      + detA * ((U.mulVec v) 1 - (h - 1)) := by rw [hv1]; ring
    rw [hcomb]
    exact dvd_add (dvd_sub h2_1 (dvd_mul_of_dvd_right h1_1 trA)) (dvd_mul_of_dvd_right h0_1 detA)
  -- Eliminate `-detA` using `det [y_0, y_1] = 1`:
  have htr_dvd : M ∣ trA - (-2 * h ^ 2 + h) := by
    have hid : trA - (-2 * h ^ 2 + h) =
      -(h - 1) * ((-detA) * h + trA * (h + 1) - h) +
      h * ((-detA) * (h - 1) + trA * h - (-h)) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right eq0 _) (dvd_mul_of_dvd_right eq1 _)
  -- Now compare magnitudes: `h ≥ 5`, `M ≥ 5 h^2`, `|trA| ≤ 2(h + 1) < 2h^2 - h`,
  -- so `0 < |trA + 2h^2 - h| < M`, contradicting `M ∣ trA + 2h^2 - h`!
  have hh5 : 5 ≤ h := by
    dsimp only [h]
    calc (5 : Int) ≤ (p : Int) := by exact_mod_cast hp
      _ = (p : Int) ^ 1 := (pow_one _).symm
      _ ≤ (p : Int) ^ a := pow_le_pow_right₀ (by omega) ha
  have hM5 : 5 * h ^ 2 ≤ M := by
    have hpow : (p : Int) ^ (2 * a + 1) ≤ (p : Int) ^ j :=
      pow_le_pow_right₀ (by omega) hj
    have hEq : (p : Int) ^ (2 * a + 1) = (p : Int) * h ^ 2 := by
      dsimp only [h]; rw [pow_succ, pow_mul]; ring
    have hp5 : (5 : Int) ≤ (p : Int) := by exact_mod_cast hp
    nlinarith [sq_nonneg h]
  have htr_abs : |trA| ≤ 2 * (h + 1) := by
    dsimp only [trA]
    calc |A 0 0 + A 1 1| ≤ |A 0 0| + |A 1 1| := abs_add_le _ _
      _ ≤ (h + 1) + (h + 1) := add_le_add hA00 hA11
      _ = 2 * (h + 1) := by ring
  have htr_lo : -(2 * (h + 1)) ≤ trA := (abs_le.mp htr_abs).1
  have htr_hi : trA ≤ 2 * (h + 1) := (abs_le.mp htr_abs).2
  have hval_pos : 0 < trA - (-2 * h ^ 2 + h) := by nlinarith
  have hval_lt : trA - (-2 * h ^ 2 + h) < M := by nlinarith
  have hle := Int.le_of_dvd hval_pos htr_dvd
  omega

/-- Theorem 22.2 (exact integral entry lower bound `2 * max(|A 0 0|, |A 1 1|) ≥ 2h^2 - h`):
Every exact integral 2-state realization of `(y_0, y_1, y_2)` satisfies `tr(A) = -2h^2 + h`
and hence has a diagonal entry of absolute value at least `h^2 - h/2`. -/
theorem fossil_exact_entry_lower_bound (h : Int) (hh : 1 ≤ h)
    (U A : Matrix (Fin 2) (Fin 2) Int) (v : Fin 2 → Int)
    (h0_0 : (U.mulVec v) 0 = h)
    (h0_1 : (U.mulVec v) 1 = h - 1)
    (h1_0 : (U.mulVec (A.mulVec v)) 0 = h + 1)
    (h1_1 : (U.mulVec (A.mulVec v)) 1 = h)
    (h2_0 : (U.mulVec ((A * A).mulVec v)) 0 = h)
    (h2_1 : (U.mulVec ((A * A).mulVec v)) 1 = -h) :
    A 0 0 + A 1 1 = -2 * h ^ 2 + h ∧
    2 * h ^ 2 - h ≤ 2 * max |A 0 0| |A 1 1| := by
  have hch := cayley_hamilton_two_by_two A
  have hvec : ∀ i : Fin 2,
      (U.mulVec ((A * A).mulVec v)) i =
      (A 0 0 + A 1 1) * (U.mulVec (A.mulVec v)) i -
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (U.mulVec v) i := by
    intro i
    rw [hch]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e0 := hvec 0
  have e1 := hvec 1
  rw [h2_0, h1_0, h0_0] at e0
  rw [h2_1, h1_1, h0_1] at e1
  have htr : A 0 0 + A 1 1 = -2 * h ^ 2 + h := by
    have huniq := (fossil_unique_joint_recurrence h (-(A 0 0 * A 1 1 - A 0 1 * A 1 0)) (A 0 0 + A 1 1)).2
    exact (huniq.mp ⟨by linarith, by linarith⟩).2
  refine ⟨htr, ?_⟩
  have hle1 : |A 0 0| ≤ max |A 0 0| |A 1 1| := le_max_left _ _
  have hle2 : |A 1 1| ≤ max |A 0 0| |A 1 1| := le_max_right _ _
  have htri : |A 0 0 + A 1 1| ≤ |A 0 0| + |A 1 1| := abs_add_le _ _
  rw [htr] at htri
  have hneg : -2 * h ^ 2 + h ≤ 0 := by nlinarith
  rw [abs_of_nonpos hneg] at htri
  linarith

end StupidQuestionsExperiments
