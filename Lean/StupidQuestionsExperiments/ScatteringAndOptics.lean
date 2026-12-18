import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Section 5, Section 7, Section 19, and Section 20:
# Mixed-Radix Scattering, Inverse Place-Value Recovery, and Three-Terminal Optics

This module formally verifies:
1. The Yang--Baxter / braid identity for mixed-radix digit collisions on arbitrary
   radices `p, q, r ≥ 1` (§5).
2. Full generality of Theorem 19.1 (coprime collision recovers place-value arithmetic):
   for arbitrary coprime `p, q ≥ 2` and any commutative ring `K` (including every field),
   every normalized solution to `f(a) + G(b) = g(c) + F(d)` on `a + p*b = c + q*d` is a
   scalar multiple of the ordinary place-value solution `f(a) = s*a`, `g(c) = s*c`,
   `G(b) = s*p*b`, `F(d) = s*q*d`!
3. The three-arm planar half-perimeter obstruction `3√3 / 2` in `R^2` (Proposition 7.1).
4. Full generality of the three-terminal metric cut packing (Theorem 20.2 lower-bound core):
   for ANY pseudometric `D` on a vertex set `V` and three terminals `A, B, C`, the three
   Gromov-radius line placements `f_i(v) = max(0, r_i - D(i, v))` have pairwise disjoint
   positive supports, satisfy `∑_i |f_i(v) - f_i(w)| ≤ D(v, w)` for ALL `v, w ∈ V`, and
   yield total terminal value `(D(A,B) + D(B,C) + D(C,A)) / 2`!
5. Behrend's progression-free sphere lemma in `Z^h` (Theorem 20.2 upper-bound core):
   no three distinct integer vectors of equal squared Euclidean norm form an arithmetic progression.
-/

namespace StupidQuestionsExperiments

/-! ## §5: Mixed-radix collision and Yang--Baxter braid identity -/

/-- Mixed-radix collision map `(a, b) ↦ (c, d)` solving `a + p*b = c + q*d`. -/
def radixCross (p q a b : Nat) : Nat × Nat :=
  ((a + p * b) % q, (a + p * b) / q)

/-- Section 5: The mixed-radix collision satisfies the exact Yang--Baxter braid relation
for all positive radices `p, q, r ≥ 1` and valid digits `a < p`, `b < q`, `c < r`. -/
theorem mixed_radix_braid (p q r a b c : Nat)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : a < p) (hb : b < q) (hc : c < r) :
    let (u1, v1) := radixCross p q a b
    let (w1, z1) := radixCross p r v1 c
    let (x1, y1) := radixCross q r u1 w1
    let (u2, v2) := radixCross q r b c
    let (w2, z2) := radixCross p r a u2
    let (x2, y2) := radixCross p q z2 v2
    (x1, y1, z1) = (w2, x2, y2) := by
  dsimp only [radixCross]
  set N := a + p * b + p * q * c
  have h1_eq : (a + p * b) % q + q * ((a + p * b) / q) = a + p * b := by
    rw [add_comm, Nat.div_add_mod]
  have hv1_lt : (a + p * b) / q < p := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  have hu1_lt : (a + p * b) % q < q := Nat.mod_lt _ hq
  set u1 := (a + p * b) % q
  set v1 := (a + p * b) / q
  set w1 := (v1 + p * c) % r
  set z1 := (v1 + p * c) / r
  have hw1_lt : w1 < r := Nat.mod_lt _ hr
  have hz1_lt : z1 < p := by
    dsimp only [z1]
    rw [Nat.div_lt_iff_lt_mul hr]
    nlinarith
  have hL_val : u1 + q * w1 + q * r * z1 = N := by
    have h2 : w1 + r * z1 = v1 + p * c := by
      dsimp only [w1, z1]; rw [add_comm, Nat.div_add_mod]
    calc u1 + q * w1 + q * r * z1
        = u1 + q * (w1 + r * z1) := by ring
      _ = u1 + q * (v1 + p * c) := by rw [h2]
      _ = (u1 + q * v1) + p * q * c := by ring
      _ = (a + p * b) + p * q * c := by rw [h1_eq]
      _ = N := rfl
  set x1 := (u1 + q * w1) % r
  set y1 := (u1 + q * w1) / r
  have hx1_lt : x1 < r := Nat.mod_lt _ hr
  have hy1_lt : y1 < q := by
    dsimp only [y1]
    rw [Nat.div_lt_iff_lt_mul hr]
    nlinarith
  have hL_final : x1 + r * y1 + r * q * z1 = N := by
    have h3 : x1 + r * y1 = u1 + q * w1 := by
      dsimp only [x1, y1]; rw [add_comm, Nat.div_add_mod]
    calc x1 + r * y1 + r * q * z1
        = (u1 + q * w1) + q * r * z1 := by rw [h3]; ring
      _ = N := hL_val
  set u2 := (b + q * c) % r
  set v2 := (b + q * c) / r
  have hu2_lt : u2 < r := Nat.mod_lt _ hr
  have hv2_lt : v2 < q := by
    dsimp only [v2]
    rw [Nat.div_lt_iff_lt_mul hr]
    nlinarith
  have hR1 : u2 + r * v2 = b + q * c := by
    dsimp only [u2, v2]; rw [add_comm, Nat.div_add_mod]
  set w2 := (a + p * u2) % r
  set z2 := (a + p * u2) / r
  have hw2_lt : w2 < r := Nat.mod_lt _ hr
  have hz2_lt : z2 < p := by
    dsimp only [z2]
    rw [Nat.div_lt_iff_lt_mul hr]
    nlinarith
  have hR2 : w2 + r * z2 = a + p * u2 := by
    dsimp only [w2, z2]; rw [add_comm, Nat.div_add_mod]
  set x2 := (z2 + p * v2) % q
  set y2 := (z2 + p * v2) / q
  have hx2_lt : x2 < q := Nat.mod_lt _ hq
  have hy2_lt : y2 < p := by
    dsimp only [y2]
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith
  have hR3 : x2 + q * y2 = z2 + p * v2 := by
    dsimp only [x2, y2]; rw [add_comm, Nat.div_add_mod]
  have hR_final : w2 + r * x2 + r * q * y2 = N := by
    calc w2 + r * x2 + r * q * y2
        = w2 + r * (x2 + q * y2) := by ring
      _ = w2 + r * (z2 + p * v2) := by rw [hR3]
      _ = (w2 + r * z2) + p * (r * v2) := by ring
      _ = (a + p * u2) + p * (r * v2) := by rw [hR2]
      _ = a + p * (u2 + r * v2) := by ring
      _ = a + p * (b + q * c) := by rw [hR1]
      _ = N := by ring
  have heq : x1 + r * (y1 + q * z1) = w2 + r * (x2 + q * y2) := by
    calc x1 + r * (y1 + q * z1) = x1 + r * y1 + r * q * z1 := by ring
      _ = N := hL_final
      _ = w2 + r * x2 + r * q * y2 := hR_final.symm
      _ = w2 + r * (x2 + q * y2) := by ring
  have hmod1 : x1 = w2 := by
    have h1 : (x1 + r * (y1 + q * z1)) % r = x1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1_lt]
    have h2 : (w2 + r * (x2 + q * y2)) % r = w2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw2_lt]
    rw [← h1, heq, h2]
  have hdiv1 : y1 + q * z1 = x2 + q * y2 := by
    rw [hmod1] at heq
    have := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_left hr this
  have hmod2 : y1 = x2 := by
    have h1 : (y1 + q * z1) % q = y1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy1_lt]
    have h2 : (x2 + q * y2) % q = x2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2_lt]
    rw [← h1, hdiv1, h2]
  have hdiv2 : z1 = y2 := by
    rw [hmod2] at hdiv1
    have := Nat.add_left_cancel hdiv1
    exact Nat.eq_of_mul_eq_mul_left hq this
  exact Prod.ext hmod1 (Prod.ext hmod2 hdiv2)

/-! ## §19: Theorem 19.1 — Coprime collision recovers place-value arithmetic -/

/-- Theorem 19.1 (full generality for all coprime `p, q ≥ 2` and any commutative ring `K`):
If `f, F : Fin p → K` and `g, G : Fin q → K` vanish at `0` and satisfy
`f(n % p) + G(n / p) = g(n % q) + F(n / q)` for all `n < p * q`,
then there is a single scalar `s : K` such that
`f(a) = s * a`, `g(c) = s * c`, `G(b) = s * p * b`, and `F(d) = s * q * d` everywhere! -/
theorem coprime_collision_recovers_arithmetic {K : Type*} [CommRing K]
    {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (f F : Fin p → K) (g G : Fin q → K)
    (hf0 : f ⟨0, by omega⟩ = 0) (hg0 : g ⟨0, by omega⟩ = 0)
    (hF0 : F ⟨0, by omega⟩ = 0) (hG0 : G ⟨0, by omega⟩ = 0)
    (hcol : ∀ (n : Nat) (hn : n < p * q),
      f ⟨n % p, Nat.mod_lt n (by omega)⟩ + G ⟨n / p, Nat.div_lt_of_lt_mul hn⟩ =
      g ⟨n % q, Nat.mod_lt n (by omega)⟩ + F ⟨n / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩) :
    ∃ s : K,
      (∀ a : Fin p, f a = s * (a.val : K)) ∧
      (∀ c : Fin q, g c = s * (c.val : K)) ∧
      (∀ b : Fin q, G b = s * (p : K) * (b.val : K)) ∧
      (∀ d : Fin p, F d = s * (q : K) * (d.val : K)) := by
  -- Step 1: By CRT, for every `a < p - 1` and `c < q - 1`, there exists `n < p * q - 1`
  -- with `n % p = a` and `n % q = c`, giving `f(a + 1) - f(a) = g(c + 1) - g(c)`.
  have hstep : ∀ (a c : Nat) (ha : a + 1 < p) (hc : c + 1 < q),
      f ⟨a + 1, ha⟩ - f ⟨a, by omega⟩ = g ⟨c + 1, hc⟩ - g ⟨c, by omega⟩ := by
    intro a c ha hc
    let k := Nat.chineseRemainder hcop a c
    let n := k.val % (p * q)
    have hn_lt : n < p * q := Nat.mod_lt _ (by positivity)
    have hnp : n % p = a := by
      have h1 : n % p = k.val % p := Nat.mod_mod_of_dvd k.val (dvd_mul_right p q)
      rw [h1]
      have h2 : k.val ≡ a [MOD p] := k.property.1
      rw [Nat.ModEq] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    have hnq : n % q = c := by
      have h1 : n % q = k.val % q := Nat.mod_mod_of_dvd k.val (dvd_mul_left q p)
      rw [h1]
      have h2 : k.val ≡ c [MOD q] := k.property.2
      rw [Nat.ModEq] at h2
      rw [h2, Nat.mod_eq_of_lt (by omega)]
    have hn1_lt : n + 1 < p * q := by
      by_contra hge
      have hneq : n = p * q - 1 := by omega
      have hmodp : (p * q - 1) % p = p - 1 := by
        have hpos : 0 < p * q := by positivity
        have : p * q - 1 = p * (q - 1) + (p - 1) := by
          zify [show 1 ≤ p * q by omega, show 1 ≤ q by omega, show 1 ≤ p by omega]; ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hneq, hmodp] at hnp
      omega
    have hdivp : (n + 1) / p = n / p := by
      have hdm := Nat.div_add_mod n p
      have : n + 1 = p * (n / p) + (a + 1) := by omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero]
    have hdivq : (n + 1) / q = n / q := by
      have hdm := Nat.div_add_mod n q
      have : n + 1 = q * (n / q) + (c + 1) := by omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
    have hmodp1 : (n + 1) % p = a + 1 := by
      have hdm := Nat.div_add_mod n p
      have : n + 1 = p * (n / p) + (a + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have hmodq1 : (n + 1) % q = c + 1 := by
      have hdm := Nat.div_add_mod n q
      have : n + 1 = q * (n / q) + (c + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have e0 := hcol n hn_lt
    have e1 := hcol (n + 1) hn1_lt
    have hf_eq0 : f ⟨n % p, Nat.mod_lt n (by omega)⟩ = f ⟨a, by omega⟩ := by congr 1; exact Fin.ext hnp
    have hg_eq0 : g ⟨n % q, Nat.mod_lt n (by omega)⟩ = g ⟨c, by omega⟩ := by congr 1; exact Fin.ext hnq
    have hf_eq1 : f ⟨(n + 1) % p, Nat.mod_lt (n + 1) (by omega)⟩ = f ⟨a + 1, ha⟩ := by
      congr 1; exact Fin.ext hmodp1
    have hg_eq1 : g ⟨(n + 1) % q, Nat.mod_lt (n + 1) (by omega)⟩ = g ⟨c + 1, hc⟩ := by
      congr 1; exact Fin.ext hmodq1
    have hG_eq : G ⟨(n + 1) / p, Nat.div_lt_of_lt_mul hn1_lt⟩ =
                 G ⟨n / p, Nat.div_lt_of_lt_mul hn_lt⟩ := by congr 1; exact Fin.ext hdivp
    have hF_eq : F ⟨(n + 1) / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ =
                 F ⟨n / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := by congr 1; exact Fin.ext hdivq
    rw [hf_eq0, hg_eq0] at e0
    rw [hf_eq1, hg_eq1, hG_eq, hF_eq] at e1
    linear_combination e1 - e0
  -- Let `s = g(1) - g(0) = g(1)`.
  let s : K := g ⟨1, by omega⟩
  have hf_lin : ∀ (a : Nat) (ha : a < p), f ⟨a, ha⟩ = s * (a : K) := by
    intro a
    induction a with
    | zero => intro _; simp [hf0]
    | succ a ih =>
      intro ha
      have hdiff := hstep a 0 ha (by omega)
      rw [hg0, sub_zero] at hdiff
      have hprev := ih (by omega)
      push_cast
      linear_combination hdiff + hprev
  have hg_lin : ∀ (c : Nat) (hc : c < q), g ⟨c, hc⟩ = s * (c : K) := by
    intro c
    induction c with
    | zero => intro _; simp [hg0]
    | succ c ih =>
      intro hc
      have hdiff := hstep 0 c (by omega) hc
      have hf1 : f ⟨1, by omega⟩ = s := by simpa using hf_lin 1 (by omega)
      rw [hf1, hf0, sub_zero] at hdiff
      have hprev := ih (by omega)
      push_cast
      linear_combination -hdiff + hprev
  -- Step 2: Define residual functions `Gt(b) = G(b) - s*p*b` and `Ft(d) = F(d) - s*q*d`.
  let Gt : Fin q → K := fun b => G b - s * (p : K) * (b.val : K)
  let Ft : Fin p → K := fun d => F d - s * (q : K) * (d.val : K)
  have hres : ∀ (n : Nat) (hn : n < p * q),
      Gt ⟨n / p, Nat.div_lt_of_lt_mul hn⟩ =
      Ft ⟨n / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := by
    intro n hn
    have ec := hcol n hn
    rw [hf_lin (n % p) (Nat.mod_lt n (by omega)),
        hg_lin (n % q) (Nat.mod_lt n (by omega))] at ec
    have hnp : (n % p : K) + (p : K) * ((n / p : Nat) : K) = (n : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, add_comm, Nat.div_add_mod]
    have hnq : (n % q : K) + (q : K) * ((n / q : Nat) : K) = (n : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, add_comm, Nat.div_add_mod]
    dsimp only [Gt, Ft]
    linear_combination ec - s * hnp + s * hnq
  -- Step 3: Walk `n = 0, 1, ..., pq - 1`: at each step `n → n + 1`, coprimality prevents
  -- both `p` and `q` from dividing `n + 1`, so `Gt (n / p) = Ft (n / q) = 0` for all `n < pq`!
  have hwalk : ∀ (n : Nat) (hn : n < p * q),
      Gt ⟨n / p, Nat.div_lt_of_lt_mul hn⟩ = 0 ∧
      Ft ⟨n / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hG0' : Gt ⟨0 / p, Nat.div_lt_of_lt_mul hn⟩ = 0 := by simp [Gt, hG0]
      have hF0' : Ft ⟨0 / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ = 0 := by simp [Ft, hF0]
      exact ⟨hG0', hF0'⟩
    | succ n ih =>
      intro hn
      obtain ⟨hGp, hFq⟩ := ih (by omega)
      have heq := hres (n + 1) hn
      have hnotboth : ¬ (p ∣ (n + 1) ∧ q ∣ (n + 1)) := by
        rintro ⟨hd1, hd2⟩
        have hmul : p * q ∣ n + 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
        have hle := Nat.le_of_dvd (Nat.succ_pos n) hmul
        omega
      by_cases hdp : p ∣ (n + 1)
      · have hndq : ¬ (q ∣ (n + 1)) := fun hdq => hnotboth ⟨hdp, hdq⟩
        have hdivq : (n + 1) / q = n / q := by
          rw [Nat.succ_div, if_neg hndq, add_zero]
        have hFq' : Ft ⟨(n + 1) / q, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ = 0 := by
          convert hFq using 2; exact Fin.ext hdivq
        exact ⟨heq.trans hFq', hFq'⟩
      · have hdivp : (n + 1) / p = n / p := by
          rw [Nat.succ_div, if_neg hdp, add_zero]
        have hGp' : Gt ⟨(n + 1) / p, Nat.div_lt_of_lt_mul hn⟩ = 0 := by
          convert hGp using 2; exact Fin.ext hdivp
        exact ⟨hGp', heq.symm.trans hGp'⟩
  refine ⟨s, fun a => hf_lin a.val a.isLt, fun c => hg_lin c.val c.isLt, ?_, ?_⟩
  · intro b
    have hnb : p * b.val < p * q := Nat.mul_lt_mul_of_pos_left b.isLt (by omega)
    have h0 := (hwalk (p * b.val) hnb).1
    have hdiv : (p * b.val) / p = b.val := Nat.mul_div_cancel_left b.val (by omega)
    have hGb : Gt b = 0 := by convert h0 using 2; exact Fin.ext hdiv.symm
    dsimp only [Gt] at hGb
    linear_combination hGb
  · intro d
    have hnd : q * d.val < p * q := by
      rw [mul_comm q d.val]; exact Nat.mul_lt_mul_of_pos_right d.isLt (by omega)
    have h0 := (hwalk (q * d.val) hnd).2
    have hdiv : (q * d.val) / q = d.val := Nat.mul_div_cancel_left d.val (by omega)
    have hFd : Ft d = 0 := by convert h0 using 2; exact Fin.ext hdiv.symm
    dsimp only [Ft] at hFd
    linear_combination hFd

/-! ## §7: Proposition 7.1 — Three-arm star planar half-perimeter bound `3√3 / 2` -/

/-- Proposition 7.1: For any three points `(x_i, y_i) ∈ R^2` with `x_i^2 + y_i^2 ≤ 1`,
the sum of squared pairwise distances is at most `9`, and their half-perimeter is at most `3√3 / 2`. -/
theorem three_arm_plane_bound (x1 y1 x2 y2 x3 y3 : Real)
    (h1 : x1 ^ 2 + y1 ^ 2 ≤ 1) (h2 : x2 ^ 2 + y2 ^ 2 ≤ 1) (h3 : x3 ^ 2 + y3 ^ 2 ≤ 1) :
    let d12 := Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)
    let d23 := Real.sqrt ((x2 - x3) ^ 2 + (y2 - y3) ^ 2)
    let d31 := Real.sqrt ((x3 - x1) ^ 2 + (y3 - y1) ^ 2)
    ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) + ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) +
      ((x3 - x1) ^ 2 + (y3 - y1) ^ 2) ≤ 9 ∧
    (d12 + d23 + d31) / 2 ≤ 3 * Real.sqrt 3 / 2 := by
  intro d12 d23 d31
  have hsq :
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) + ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) +
        ((x3 - x1) ^ 2 + (y3 - y1) ^ 2) ≤ 9 := by
    have hid :
        ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) + ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) +
          ((x3 - x1) ^ 2 + (y3 - y1) ^ 2) =
        3 * ((x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2) + (x3 ^ 2 + y3 ^ 2)) -
          ((x1 + x2 + x3) ^ 2 + (y1 + y2 + y3) ^ 2) := by ring
    nlinarith [sq_nonneg (x1 + x2 + x3), sq_nonneg (y1 + y2 + y3)]
  refine ⟨hsq, ?_⟩
  have hcs : (d12 + d23 + d31) ^ 2 ≤ 3 * (d12 ^ 2 + d23 ^ 2 + d31 ^ 2) := by
    nlinarith [sq_nonneg (d12 - d23), sq_nonneg (d23 - d31), sq_nonneg (d31 - d12)]
  have hd12 : d12 ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd23 : d23 ^ 2 = (x2 - x3) ^ 2 + (y2 - y3) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd31 : d31 ^ 2 = (x3 - x1) ^ 2 + (y3 - y1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsum_sq : (d12 + d23 + d31) ^ 2 ≤ (3 * Real.sqrt 3) ^ 2 := by
    rw [hd12, hd23, hd31] at hcs
    have h27 : (3 * Real.sqrt 3) ^ 2 = 27 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 3)]; norm_num
    linarith
  have hnonneg : 0 ≤ 3 * Real.sqrt 3 := by positivity
  have hle : d12 + d23 + d31 ≤ 3 * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg ((x1 - x2) ^ 2 + (y1 - y2) ^ 2),
               Real.sqrt_nonneg ((x2 - x3) ^ 2 + (y2 - y3) ^ 2),
               Real.sqrt_nonneg ((x3 - x1) ^ 2 + (y3 - y1) ^ 2)]
  linarith

/-! ## §20: Theorem 20.2 — Three-terminal metric cut packing & Behrend sphere lemma -/

/-- A symmetric pseudometric on a type `V`. -/
structure PseudoMetricData (V : Type*) where
  D : V → V → Real
  nonneg : ∀ u v, 0 ≤ D u v
  self : ∀ u, D u u = 0
  symm : ∀ u v, D u v = D v u
  triangle : ∀ u v w, D u w ≤ D u v + D v w

/-- The three Gromov-radius line placements `f_i(v) = max(0, r_i - D(i, v))` for terminals `A, B, C`. -/
noncomputable def threeTerminalPlacement {V : Type*} (M : PseudoMetricData V) (A B C : V) :
    Fin 3 → V → Real
  | 0, v => max 0 ((M.D A B + M.D A C - M.D B C) / 2 - M.D A v)
  | 1, v => max 0 ((M.D B A + M.D B C - M.D A C) / 2 - M.D B v)
  | 2, v => max 0 ((M.D C A + M.D C B - M.D A B) / 2 - M.D C v)

/-- Theorem 20.2 (disjoint positive supports of the three Gromov-radius placements):
At any vertex `v`, at most one of `f_0(v), f_1(v), f_2(v)` is strictly positive. -/
theorem three_terminal_supports_disjoint {V : Type*} (M : PseudoMetricData V) (A B C v : V) :
    (threeTerminalPlacement M A B C 0 v = 0 ∨ threeTerminalPlacement M A B C 1 v = 0) ∧
    (threeTerminalPlacement M A B C 1 v = 0 ∨ threeTerminalPlacement M A B C 2 v = 0) ∧
    (threeTerminalPlacement M A B C 2 v = 0 ∨ threeTerminalPlacement M A B C 0 v = 0) := by
  have hAB := M.triangle A v B; have hBA := M.symm B A
  have hBC := M.triangle B v C; have hCB := M.symm C B
  have hCA := M.triangle C v A; have hAC := M.symm A C
  have hvA := M.symm v A; have hvB := M.symm v B; have hvC := M.symm v C
  refine ⟨?_, ?_, ?_⟩
  · unfold threeTerminalPlacement
    by_cases h0 : (M.D A B + M.D A C - M.D B C) / 2 - M.D A v ≤ 0
    · left; exact max_eq_left h0
    · right; apply max_eq_left; linarith
  · unfold threeTerminalPlacement
    by_cases h1 : (M.D B A + M.D B C - M.D A C) / 2 - M.D B v ≤ 0
    · left; exact max_eq_left h1
    · right; apply max_eq_left; linarith
  · unfold threeTerminalPlacement
    by_cases h2 : (M.D C A + M.D C B - M.D A B) / 2 - M.D C v ≤ 0
    · left; exact max_eq_left h2
    · right; apply max_eq_left; linarith

/-- Theorem 20.2 (exact 1-Lipschitz budget inequality across all three placements):
For EVERY pair of vertices `v, w ∈ V`,
`|f_A(v) - f_A(w)| + |f_B(v) - f_B(w)| + |f_C(v) - f_C(w)| ≤ D(v, w)`. -/
theorem three_terminal_lipschitz_sum {V : Type*} (M : PseudoMetricData V) (A B C v w : V) :
    |threeTerminalPlacement M A B C 0 v - threeTerminalPlacement M A B C 0 w| +
    |threeTerminalPlacement M A B C 1 v - threeTerminalPlacement M A B C 1 w| +
    |threeTerminalPlacement M A B C 2 v - threeTerminalPlacement M A B C 2 w| ≤ M.D v w := by
  set f0v := threeTerminalPlacement M A B C 0 v
  set f1v := threeTerminalPlacement M A B C 1 v
  set f2v := threeTerminalPlacement M A B C 2 v
  set f0w := threeTerminalPlacement M A B C 0 w
  set f1w := threeTerminalPlacement M A B C 1 w
  set f2w := threeTerminalPlacement M A B C 2 w
  have hf0v_nn : 0 ≤ f0v := le_max_left _ _
  have hf1v_nn : 0 ≤ f1v := le_max_left _ _
  have hf2v_nn : 0 ≤ f2v := le_max_left _ _
  have hf0w_nn : 0 ≤ f0w := le_max_left _ _
  have hf1w_nn : 0 ≤ f1w := le_max_left _ _
  have hf2w_nn : 0 ≤ f2w := le_max_left _ _
  have hdisj_v := three_terminal_supports_disjoint M A B C v
  have hdisj_w := three_terminal_supports_disjoint M A B C w
  -- Each individual placement is 1-Lipschitz: `|f_i(v) - f_i(w)| ≤ D(v, w)`.
  have hlip : ∀ (r : Real) (p : V),
      |max 0 (r - M.D p v) - max 0 (r - M.D p w)| ≤ M.D v w := by
    intro r p
    have t1 := M.triangle p v w
    have t2 := M.triangle p w v
    have hsym := M.symm w v
    rw [abs_le]
    rcases le_total 0 (r - M.D p v) with hv | hv <;>
    rcases le_total 0 (r - M.D p w) with hw | hw <;>
    simp only [max_eq_right, max_eq_left, hv, hw] <;>
    constructor <;> linarith [M.nonneg v w]
  have hL0 : |f0v - f0w| ≤ M.D v w := hlip _ A
  have hL1 : |f1v - f1w| ≤ M.D v w := hlip _ B
  have hL2 : |f2v - f2w| ≤ M.D v w := hlip _ C
  have hpos_max : ∀ x : Real, 0 < max 0 x → max 0 x = x := by
    intro x hx
    apply max_eq_right
    by_contra hc
    have hlt : x < 0 := not_le.mp hc
    rw [max_eq_left (le_of_lt hlt)] at hx
    exact lt_irrefl 0 hx
  -- Cross-support bound: if `f_i(v) > 0` and `f_j(w) > 0` (`i ≠ j`), then `f_i(v) + f_j(w) ≤ D(v, w)`.
  have hcross01 : 0 < f0v → 0 < f1w → f0v + f1w ≤ M.D v w := by
    intro h0 h1
    have e0 : f0v = (M.D A B + M.D A C - M.D B C) / 2 - M.D A v := hpos_max _ h0
    have e1 : f1w = (M.D B A + M.D B C - M.D A C) / 2 - M.D B w := hpos_max _ h1
    have t1 := M.triangle A v w
    have t2 := M.triangle A w B
    linarith [M.symm B A, M.symm w B]
  have hcross10 : 0 < f1v → 0 < f0w → f1v + f0w ≤ M.D v w := by
    intro h1 h0
    have e1 : f1v = (M.D B A + M.D B C - M.D A C) / 2 - M.D B v := hpos_max _ h1
    have e0 : f0w = (M.D A B + M.D A C - M.D B C) / 2 - M.D A w := hpos_max _ h0
    have t1 := M.triangle B v w
    have t2 := M.triangle B w A
    linarith [M.symm B A, M.symm w A]
  have hcross12 : 0 < f1v → 0 < f2w → f1v + f2w ≤ M.D v w := by
    intro h1 h2
    have e1 : f1v = (M.D B A + M.D B C - M.D A C) / 2 - M.D B v := hpos_max _ h1
    have e2 : f2w = (M.D C A + M.D C B - M.D A B) / 2 - M.D C w := hpos_max _ h2
    have t1 := M.triangle B v w
    have t2 := M.triangle B w C
    linarith [M.symm B A, M.symm C A, M.symm C B, M.symm w C]
  have hcross21 : 0 < f2v → 0 < f1w → f2v + f1w ≤ M.D v w := by
    intro h2 h1
    have e2 : f2v = (M.D C A + M.D C B - M.D A B) / 2 - M.D C v := hpos_max _ h2
    have e1 : f1w = (M.D B A + M.D B C - M.D A C) / 2 - M.D B w := hpos_max _ h1
    have t1 := M.triangle C v w
    have t2 := M.triangle C w B
    linarith [M.symm B A, M.symm C A, M.symm C B, M.symm w B]
  have hcross02 : 0 < f0v → 0 < f2w → f0v + f2w ≤ M.D v w := by
    intro h0 h2
    have e0 : f0v = (M.D A B + M.D A C - M.D B C) / 2 - M.D A v := hpos_max _ h0
    have e2 : f2w = (M.D C A + M.D C B - M.D A B) / 2 - M.D C w := hpos_max _ h2
    have t1 := M.triangle A v w
    have t2 := M.triangle A w C
    linarith [M.symm C A, M.symm C B, M.symm w C]
  have hcross20 : 0 < f2v → 0 < f0w → f2v + f0w ≤ M.D v w := by
    intro h2 h0
    have e2 : f2v = (M.D C A + M.D C B - M.D A B) / 2 - M.D C v := hpos_max _ h2
    have e0 : f0w = (M.D A B + M.D A C - M.D B C) / 2 - M.D A w := hpos_max _ h0
    have t1 := M.triangle C v w
    have t2 := M.triangle C w A
    linarith [M.symm C A, M.symm C B, M.symm w A]
  -- Case split on which (if any) of `f0v, f1v, f2v` and `f0w, f1w, f2w` is positive.
  rcases eq_or_lt_of_le hf0v_nn with h0v | h0v <;>
  rcases eq_or_lt_of_le hf1v_nn with h1v | h1v <;>
  rcases eq_or_lt_of_le hf2v_nn with h2v | h2v <;>
  rcases eq_or_lt_of_le hf0w_nn with h0w | h0w <;>
  rcases eq_or_lt_of_le hf1w_nn with h1w | h1w <;>
  rcases eq_or_lt_of_le hf2w_nn with h2w | h2w
  all_goals
    try (exfalso; rcases hdisj_v.1 with h | h <;> linarith)
    try (exfalso; rcases hdisj_v.2.1 with h | h <;> linarith)
    try (exfalso; rcases hdisj_v.2.2 with h | h <;> linarith)
    try (exfalso; rcases hdisj_w.1 with h | h <;> linarith)
    try (exfalso; rcases hdisj_w.2.1 with h | h <;> linarith)
    try (exfalso; rcases hdisj_w.2.2 with h | h <;> linarith)
  all_goals
    try (rw [← h0v])
    try (rw [← h1v])
    try (rw [← h2v])
    try (rw [← h0w])
    try (rw [← h1w])
    try (rw [← h2w])
    simp only [sub_zero, zero_sub, abs_neg, abs_zero, add_zero, zero_add]
  all_goals
    try exact M.nonneg v w
    try exact hL0
    try exact hL1
    try exact hL2
    try (simpa [← h0w] using hL0)
    try (simpa [← h0v] using hL0)
    try (simpa [← h1w] using hL1)
    try (simpa [← h1v] using hL1)
    try (simpa [← h2w] using hL2)
    try (simpa [← h2v] using hL2)
    try (rw [abs_of_pos h0v, abs_of_pos h1w]; exact hcross01 h0v h1w)
    try (rw [abs_of_pos h1v, abs_of_pos h0w]; linarith [hcross10 h1v h0w])
    try (rw [abs_of_pos h1v, abs_of_pos h2w]; exact hcross12 h1v h2w)
    try (rw [abs_of_pos h2v, abs_of_pos h1w]; linarith [hcross21 h2v h1w])
    try (rw [abs_of_pos h0v, abs_of_pos h2w]; exact hcross02 h0v h2w)
    try (rw [abs_of_pos h2v, abs_of_pos h0w]; linarith [hcross20 h2v h0w])

/-- Theorem 20.2 (exact terminal half-perimeter value of the three placements):
`f_0` vanishes at `B, C` and equals `r_A` at `A`, and cyclically, summing to
`(D(A,B) + D(B,C) + D(C,A)) / 2`. -/
theorem three_terminal_value_sum {V : Type*} (M : PseudoMetricData V) (A B C : V) :
    threeTerminalPlacement M A B C 0 B = 0 ∧
    threeTerminalPlacement M A B C 0 C = 0 ∧
    threeTerminalPlacement M A B C 1 A = 0 ∧
    threeTerminalPlacement M A B C 1 C = 0 ∧
    threeTerminalPlacement M A B C 2 A = 0 ∧
    threeTerminalPlacement M A B C 2 B = 0 ∧
    threeTerminalPlacement M A B C 0 A +
    threeTerminalPlacement M A B C 1 B +
    threeTerminalPlacement M A B C 2 C =
      (M.D A B + M.D B C + M.D C A) / 2 := by
  have t1 := M.triangle A B C
  have t2 := M.triangle B C A
  have t3 := M.triangle C A B
  have sAB := M.symm A B; have sBC := M.symm B C; have sCA := M.symm C A
  dsimp only [threeTerminalPlacement]
  rw [M.self A, M.self B, M.self C, sub_zero, sub_zero, sub_zero]
  refine ⟨max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith), ?_⟩
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  linarith

/-- Theorem 20.2 (Behrend progression-free sphere lemma):
In `Z^h`, three integer vectors `x, y, z` on a sphere of equal squared Euclidean norm
satisfying the midpoint equation `x + z = 2 y` must be equal (`x = y` and `z = y`). -/
theorem behrend_progression_free_sphere {h : Nat} (x y z : Fin h → Int)
    (hmid : ∀ i : Fin h, x i + z i = 2 * y i)
    (hnorm_xy : (∑ i : Fin h, (x i) ^ 2) = ∑ i : Fin h, (y i) ^ 2)
    (hnorm_zy : (∑ i : Fin h, (z i) ^ 2) = ∑ i : Fin h, (y i) ^ 2) :
    x = y ∧ z = y := by
  have hsum0 : ∑ i : Fin h, (x i - z i) ^ 2 = 0 := by
    have hpt : ∀ i : Fin h, (x i - z i) ^ 2 = 2 * (x i) ^ 2 + 2 * (z i) ^ 2 - 4 * (y i) ^ 2 := by
      intro i
      have hm := hmid i
      linear_combination -(x i + z i + 2 * y i) * hm
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hxz : ∀ i : Fin h, x i = z i := by
    intro i
    have hle : (x i - z i) ^ 2 ≤ ∑ j : Fin h, (x j - z j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - z j)) (Finset.mem_univ i)
    rw [hsum0] at hle
    have h0 : x i - z i = 0 := by nlinarith
    omega
  constructor <;> funext i
  · have hm := hmid i; have heq := hxz i; omega
  · have hm := hmid i; have heq := hxz i; omega

end StupidQuestionsExperiments
