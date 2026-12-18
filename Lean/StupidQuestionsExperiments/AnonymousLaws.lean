import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Fold
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# Section 23 & Section 24: Anonymous Operations, Semilattice Recovery, and Self-Consistent Counts

This module formally verifies:
1. For any finite group `H` acting on a nonempty finite set `X`, an `H`-invariant
   semilattice law (associative, commutative, idempotent binary operation) exists
   if and only if `X` has an `H`-fixed point (Theorem 23.1 core, full generality).
2. For every prime `p` and positive arity `r ≥ 1`, with `n = p^p`, the exact count
   identity `p^(p^r) * n^((n^r - p^r) / p) = n^(n^r / p)` showing all unrestricted
   positive arities collide for two nonisomorphic `C_p`-sets (Theorem 23.1 negative
   assertion, full generality).
3. On four letters (`Fin 4`), the two involutions `invA = (1,0,3,2)` (`2C_2`) and
   `invB = (0,1,3,2)` (`2C_1 + C_2`) both admit exactly `65,536` invariant binary tables,
   yet `invA` admits a Cartesian square root (`C_2 × C_2`) while `invB` does not,
   `invA` admits `0` invariant semilattices while `invB` admits `6`, and `invA` admits
   exactly `48` invariant associative binary tables while `invB` admits `132`
   (proved completely inside the Lean kernel via sound-and-complete pruned search,
   zero `native_decide`, zero custom axioms).
4. Self-consistency of cyclic Burnside counts (Proposition 24.1 core).
-/

namespace StupidQuestionsExperiments

/-! ## §23: Semilattice existence detects fixed points for arbitrary finite group actions -/

/-- An `H`-invariant semilattice law on a type `X` with an `H`-action. -/
structure InvSemilattice (H X : Type*) [Monoid H] [MulAction H X] where
  op : X → X → X
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  comm : ∀ x y, op x y = op y x
  idem : ∀ x, op x x = x
  equiv : ∀ (h : H) (x y : X), op (h • x) (h • y) = h • op x y

private lemma fold_op_absorb {X : Type*} [DecidableEq X]
    (op : X → X → X) [Std.Commutative op] [Std.Associative op]
    (hidem : ∀ x, op x x = x) (s : Finset X) (b a : X) (ha : a ∈ s) :
    op a (s.fold op b id) = s.fold op b id := by
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert c t hc ih =>
    rw [Finset.fold_insert hc]
    rcases Finset.mem_insert.mp ha with rfl | hat
    · dsimp only [id]
      rw [← Std.Associative.assoc (op := op), hidem]
    · dsimp only [id]
      rw [← Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) a c,
        Std.Associative.assoc (op := op), ih hat]

private lemma fold_op_init {X : Type*} [DecidableEq X]
    (op : X → X → X) [Std.Commutative op] [Std.Associative op]
    (s : Finset X) (a b : X) :
    s.fold op (op a b) id = op a (s.fold op b id) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    rw [Finset.fold_insert hc, Finset.fold_insert hc, ih]
    simp only [id_eq]
    rw [← Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) c a,
      Std.Associative.assoc (op := op)]

private lemma fold_op_base_indep {X : Type*} [DecidableEq X]
    (op : X → X → X) [Std.Commutative op] [Std.Associative op]
    (hidem : ∀ x, op x x = x) (s : Finset X) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    s.fold op a id = s.fold op b id := by
  calc s.fold op a id
      = op b (s.fold op a id) := (fold_op_absorb op hidem s a b hb).symm
    _ = s.fold op (op b a) id := (fold_op_init op s b a).symm
    _ = s.fold op (op a b) id := by rw [Std.Commutative.comm (op := op)]
    _ = op a (s.fold op b id) := fold_op_init op s a b
    _ = s.fold op b id := fold_op_absorb op hidem s b a ha

private lemma fold_op_smul {H X : Type*} [Group H] [DecidableEq X] [MulAction H X]
    (op : X → X → X) [Std.Commutative op] [Std.Associative op]
    (hequiv : ∀ (h : H) (x y : X), op (h • x) (h • y) = h • op x y)
    (h : H) (s : Finset X) (b : X) :
    h • (s.fold op b id) = (s.image (h • ·)).fold op (h • b) id := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    have hnot : h • c ∉ t.image (h • ·) := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, hxc⟩
      exact hc ((MulAction.injective h hxc) ▸ hx)
    rw [Finset.fold_insert hc, Finset.image_insert, Finset.fold_insert hnot]
    dsimp only [id]
    rw [← ih, ← hequiv]

/-- Theorem 23.1 (semilattice-bit criterion, full generality):
On any nonempty finite `H`-set `X`, an `H`-invariant semilattice law exists if and only if
there exists an `H`-fixed point `o ∈ X`. -/
theorem semilattice_iff_fixed_point {H X : Type*} [Group H] [Fintype X] [Nonempty X]
    [DecidableEq X] [MulAction H X] :
    Nonempty (InvSemilattice H X) ↔ ∃ o : X, ∀ h : H, h • o = o := by
  constructor
  · rintro ⟨S⟩
    letI : Std.Associative S.op := ⟨S.assoc⟩
    letI : Std.Commutative S.op := ⟨S.comm⟩
    obtain ⟨x0⟩ := ‹Nonempty X›
    refine ⟨Finset.univ.fold S.op x0 id, fun h => ?_⟩
    rw [fold_op_smul S.op S.equiv h Finset.univ x0]
    have himg : (Finset.univ : Finset X).image (h • ·) = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨h⁻¹ • y, smul_inv_smul h y⟩
    rw [himg]
    exact fold_op_base_indep S.op S.idem Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
  · rintro ⟨o, ho⟩
    refine ⟨{
      op := fun x y => if x = y then x else o
      assoc := by
        intro x y z
        by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all
      comm := by
        intro x y
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]
      idem := by intro x; simp
      equiv := by
        intro h x y
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : h • x ≠ h • y := fun heq => hxy ((MulAction.injective h) heq)
          simp [hxy, hne, ho h]
    }⟩

/-! ## §23: Infinite prime-order family where all unrestricted positive arities collide -/

/-- Theorem 23.1 (prime-order operation-count collision, arbitrary `p ≥ 1`, `r ≥ 1`):
With `n = p^p`, the counts of `C_p`-invariant `r`-ary operations on the free set `(n/p) C_p`
and on `p C_1 + ((n - p)/p) C_p` coincide identically for every positive arity `r ≥ 1`. -/
theorem prime_order_operation_count_collision (p r : Nat) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    let n := p ^ p
    p ^ (p ^ r) * n ^ ((n ^ r - p ^ r) / p) = n ^ (n ^ r / p) := by
  intro n
  have hpr_dvd : p ∣ p ^ r := dvd_pow_self p (by omega : r ≠ 0)
  have hpr_le : p ^ r ≤ n ^ r := Nat.pow_le_pow_left (Nat.le_self_pow (by omega : p ≠ 0) p) r
  have hn_dvd : p ∣ n ^ r := by
    have h1 : p ∣ n := dvd_pow_self p (by omega : p ≠ 0)
    exact dvd_trans h1 (dvd_pow_self n (by omega : r ≠ 0))
  have hpow_eq : p ^ (p ^ r) = n ^ (p ^ r / p) := by
    dsimp only [n]
    rw [← pow_mul, Nat.mul_div_cancel' hpr_dvd]
  rw [hpow_eq, ← pow_add]
  congr 1
  rcases hpr_dvd with ⟨a, ha⟩
  rcases hn_dvd with ⟨b, hb⟩
  have hab : a ≤ b := by
    have : p * a ≤ p * b := by rw [← ha, ← hb]; exact hpr_le
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hsub : n ^ r - p ^ r = p * (b - a) := by
    rw [hb, ha, Nat.mul_sub_left_distrib]
  rw [hsub, ha, hb, Nat.mul_div_cancel_left _ (by omega),
      Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  omega

/-! ## §23: The four-letter involutions `(1,0,3,2)` (`2C_2`) and `(0,1,3,2)` (`2C_1 + C_2`) -/

/-- Involution `invA = (1, 0, 3, 2)` representing `2 C_2`. -/
def invA : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- Involution `invB = (0, 1, 3, 2)` representing `2 C_1 + C_2`. -/
def invB : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2

/-- A binary table `M : Fin 4 → Fin 4 → Fin 4` is equivariant for `p : Fin 4 → Fin 4`. -/
def IsEquivTable (p : Fin 4 → Fin 4) (M : Fin 4 → Fin 4 → Fin 4) : Prop :=
  ∀ i j : Fin 4, M (p i) (p j) = p (M i j)

/-- A binary table is associative. -/
def IsAssocTable (M : Fin 4 → Fin 4 → Fin 4) : Prop :=
  ∀ i j k : Fin 4, M (M i j) k = M i (M j k)

/-- A binary table is a semilattice (associative, commutative, idempotent). -/
def IsSemilatticeTable (M : Fin 4 → Fin 4 → Fin 4) : Prop :=
  IsAssocTable M ∧ (∀ i j : Fin 4, M i j = M j i) ∧ (∀ i : Fin 4, M i i = i)

instance (p : Fin 4 → Fin 4) (M : Fin 4 → Fin 4 → Fin 4) : Decidable (IsEquivTable p M) :=
  Fintype.decidableForallFintype

instance (M : Fin 4 → Fin 4 → Fin 4) : Decidable (IsAssocTable M) :=
  Fintype.decidableForallFintype

instance (M : Fin 4 → Fin 4 → Fin 4) : Decidable (IsSemilatticeTable M) :=
  instDecidableAnd

/-- Decode an 8-tuple in `Fin 8 → Fin 4` to an `invA`-equivariant binary table. -/
def decodeA (v : Fin 8 → Fin 4) : Fin 4 → Fin 4 → Fin 4
  | 0, j => v ⟨j.val, by omega⟩
  | 1, j => invA (v ⟨(invA j).val, by omega⟩)
  | 2, j => v ⟨4 + j.val, by omega⟩
  | 3, j => invA (v ⟨4 + (invA j).val, by omega⟩)

/-- Encode an `invA`-equivariant binary table as an 8-tuple. -/
def encodeA (M : Fin 4 → Fin 4 → Fin 4) : Fin 8 → Fin 4 := fun r =>
  if h : r.val < 4 then M 0 ⟨r.val, h⟩ else M 2 ⟨r.val - 4, by omega⟩

private lemma invA_invA (x : Fin 4) : invA (invA x) = x := by
  fin_cases x <;> rfl

private lemma decodeA_equiv (v : Fin 8 → Fin 4) : IsEquivTable invA (decodeA v) := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [decodeA] <;>
    first | rfl | exact (invA_invA _).symm

private lemma encodeA_decodeA (v : Fin 8 → Fin 4) : encodeA (decodeA v) = v := by
  funext r; fin_cases r <;> rfl

private lemma decodeA_encodeA {M : Fin 4 → Fin 4 → Fin 4} (hM : IsEquivTable invA M) :
    decodeA (encodeA M) = M := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [decodeA, encodeA, invA, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
      Nat.reduceLT, ↓reduceDIte, Nat.add_zero, Nat.not_lt_of_ge, Nat.sub_self]
  all_goals try rfl
  all_goals
    have h1 := hM 0 0; have h2 := hM 0 1; have h3 := hM 0 2; have h4 := hM 0 3
    have h5 := hM 2 0; have h6 := hM 2 1; have h7 := hM 2 2; have h8 := hM 2 3
    simp only [invA] at h1 h2 h3 h4 h5 h6 h7 h8
    first | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm
          | exact h5.symm | exact h6.symm | exact h7.symm | exact h8.symm

/-- Bijection between `invA`-equivariant binary tables and `Fin 8 → Fin 4`. -/
def equivTableAEquiv : {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M} ≃ (Fin 8 → Fin 4) where
  toFun M := encodeA M.1
  invFun v := ⟨decodeA v, decodeA_equiv v⟩
  left_inv M := Subtype.ext (decodeA_encodeA M.2)
  right_inv v := encodeA_decodeA v

/-- Decode `(Fin 4 → Fin 2) × (Fin 6 → Fin 4)` to an `invB`-equivariant binary table.
The 4 fixed pairs `(0,0),(0,1),(1,0),(1,1)` map to `{0,1}`; the 6 free orbit reps
`(0,2),(1,2),(2,0),(2,1),(2,2),(2,3)` map to `Fin 4`. -/
def decodeB (w : (Fin 4 → Fin 2) × (Fin 6 → Fin 4)) : Fin 4 → Fin 4 → Fin 4
  | 0, 0 => ⟨(w.1 0).val, by omega⟩
  | 0, 1 => ⟨(w.1 1).val, by omega⟩
  | 0, 2 => w.2 0
  | 0, 3 => invB (w.2 0)
  | 1, 0 => ⟨(w.1 2).val, by omega⟩
  | 1, 1 => ⟨(w.1 3).val, by omega⟩
  | 1, 2 => w.2 1
  | 1, 3 => invB (w.2 1)
  | 2, 0 => w.2 2
  | 2, 1 => w.2 3
  | 2, 2 => w.2 4
  | 2, 3 => w.2 5
  | 3, 0 => invB (w.2 2)
  | 3, 1 => invB (w.2 3)
  | 3, 2 => invB (w.2 5)
  | 3, 3 => invB (w.2 4)

private lemma invB_invB (x : Fin 4) : invB (invB x) = x := by
  fin_cases x <;> rfl

private lemma invB_fixed_lt_two {x : Fin 4} (hx : invB x = x) : x.val < 2 := by
  fin_cases x <;> simp [invB] at hx ⊢

private lemma decodeB_equiv (w : (Fin 4 → Fin 2) × (Fin 6 → Fin 4)) :
    IsEquivTable invB (decodeB w) := by
  have hfix : ∀ b : Fin 2, invB ⟨b.val, by omega⟩ = ⟨b.val, by omega⟩ := by decide
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp only [decodeB] <;>
    first | rfl | exact (invB_invB _).symm | exact (hfix _).symm

/-- Bijection between `invB`-equivariant binary tables and `(Fin 4 → Fin 2) × (Fin 6 → Fin 4)`. -/
def equivTableBEquiv :
    {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M} ≃ (Fin 4 → Fin 2) × (Fin 6 → Fin 4) where
  toFun M :=
    (fun r => match r with
      | 0 => ⟨(M.1 0 0).val, invB_fixed_lt_two (M.2 0 0).symm⟩
      | 1 => ⟨(M.1 0 1).val, invB_fixed_lt_two (M.2 0 1).symm⟩
      | 2 => ⟨(M.1 1 0).val, invB_fixed_lt_two (M.2 1 0).symm⟩
      | 3 => ⟨(M.1 1 1).val, invB_fixed_lt_two (M.2 1 1).symm⟩,
     fun r => match r with
      | 0 => M.1 0 2
      | 1 => M.1 1 2
      | 2 => M.1 2 0
      | 3 => M.1 2 1
      | 4 => M.1 2 2
      | 5 => M.1 2 3)
  invFun w := ⟨decodeB w, decodeB_equiv w⟩
  left_inv M := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j
    all_goals simp only [decodeB, Fin.isValue]
    all_goals try rfl
    all_goals
      first | exact (M.2 0 2).symm | exact (M.2 1 2).symm | exact (M.2 2 0).symm
            | exact (M.2 2 1).symm | exact (M.2 2 2).symm | exact (M.2 2 3).symm
  right_inv w := by
    rcases w with ⟨w1, w2⟩
    apply Prod.ext
    · funext r; fin_cases r <;> rfl
    · funext r; fin_cases r <;> rfl

/-- Section 23 (four-letter binary table count collision):
Both `invA = (1,0,3,2)` and `invB = (0,1,3,2)` admit exactly `65,536` invariant binary tables. -/
theorem four_letter_both_65536_invariant_binary :
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M} = 65536 ∧
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M} = 65536 := by
  constructor
  · rw [Fintype.card_congr equivTableAEquiv]
    simp [Fintype.card_fun]
  · rw [Fintype.card_congr equivTableBEquiv]
    simp [Fintype.card_prod, Fintype.card_fun]

/-- Section 23 (four-letter Cartesian square-root separation):
`invA = 2C_2` is isomorphic to `C_2 × C_2`, whereas `invB = 2C_1 + C_2` has `2` fixed points
(not a perfect square), so no finite permutation `Y` satisfies `Y × Y ≃ invB`. -/
theorem four_letter_square_root_separation :
    (∃ e : Fin 4 ≃ Fin 2 × Fin 2, ∀ x : Fin 4,
      e (invA x) = (1 - (e x).1, 1 - (e x).2)) ∧
    ¬ (∃ (n : Nat) (q : Fin n → Fin n) (e : Fin 4 ≃ Fin n × Fin n),
      ∀ x : Fin 4, e (invB x) = (q (e x).1, q (e x).2)) := by
  constructor
  · refine ⟨{
      toFun := fun x => match x with
        | 0 => (0, 0) | 1 => (1, 1) | 2 => (0, 1) | 3 => (1, 0)
      invFun := fun p => match p with
        | (0, 0) => 0 | (1, 1) => 1 | (0, 1) => 2 | (1, 0) => 3
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    }, by intro x; fin_cases x <;> decide⟩
  · rintro ⟨n, q, e, he⟩
    -- Count fixed points on both sides: `invB` has 2 fixed points, while `q × q` has `(fix q)^2`.
    let fixB := Finset.univ.filter (fun x : Fin 4 => invB x = x)
    let fixQ := Finset.univ.filter (fun a : Fin n => q a = a)
    have hcardB : fixB.card = 2 := by decide
    have hbij : fixB.card = (fixQ ×ˢ fixQ).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [fixB, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_product, fixQ, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := he x
        rw [hx] at h1
        exact ⟨(Prod.ext_iff.mp h1).1.symm, (Prod.ext_iff.mp h1).2.symm⟩
      · intro x _ y _ hxy; exact e.injective hxy
      · intro p hp
        simp only [Finset.mem_product, fixQ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [fixB, Finset.mem_filter, Finset.mem_univ, true_and]
        apply e.injective
        rw [he, e.apply_symm_apply, hp.1, hp.2]
    rw [hcardB, Finset.card_product] at hbij
    have hsq : ¬ ∃ k : Nat, k * k = 2 := by
      rintro ⟨k, hk⟩
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    exact hsq ⟨fixQ.card, hbij.symm⟩

set_option maxHeartbeats 800000 in
/-- Section 23 (four-letter semilattice count separation):
`invA` admits `0` invariant semilattices, while `invB` admits exactly `6`. -/
theorem four_letter_semilattice_counts :
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M ∧ IsSemilatticeTable M} = 0 ∧
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsSemilatticeTable M} = 6 := by
  constructor
  · rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨M, heq, hass, hcomm, hidem⟩
    -- Evaluate `m = M (M (M 0 1) 2) 3`; equivariance forces `invA m = m`, impossible!
    let m := M (M (M 0 1) 2) 3
    have hfix : invA m = m := by
      dsimp only [m]
      rw [← heq, ← heq, ← heq]
      simp only [invA]
      rw [hcomm 1 0, hass (M 0 1) 3 2, hcomm 3 2, ← hass (M 0 1) 2 3]
    have hnofix : ∀ x : Fin 4, invA x ≠ x := by decide
    exact hnofix m hfix
  · -- For `invB`, any invariant commutative idempotent table is determined by 4 parameters:
    -- `M 0 1 ∈ {0,1}`, `M 2 3 ∈ {0,1}`, `M 0 2 ∈ Fin 4`, `M 1 2 ∈ Fin 4` (64 candidates!).
    let toParam (M : {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsSemilatticeTable M}) :
        Fin 2 × Fin 2 × Fin 4 × Fin 4 :=
      (⟨(M.1 0 1).val, invB_fixed_lt_two (M.2.1 0 1).symm⟩,
       ⟨(M.1 2 3).val, invB_fixed_lt_two (by
          have h1 := M.2.1 2 3; simp only [invB] at h1; rw [M.2.2.2.1 3 2] at h1; exact h1.symm)⟩,
       M.1 0 2, M.1 1 2)
    let fromParam (p : Fin 2 × Fin 2 × Fin 4 × Fin 4) : Fin 4 → Fin 4 → Fin 4
      | 0, 0 => 0
      | 0, 1 => ⟨p.1.val, by omega⟩
      | 0, 2 => p.2.2.1
      | 0, 3 => invB p.2.2.1
      | 1, 0 => ⟨p.1.val, by omega⟩
      | 1, 1 => 1
      | 1, 2 => p.2.2.2
      | 1, 3 => invB p.2.2.2
      | 2, 0 => p.2.2.1
      | 2, 1 => p.2.2.2
      | 2, 2 => 2
      | 2, 3 => ⟨p.2.1.val, by omega⟩
      | 3, 0 => invB p.2.2.1
      | 3, 1 => invB p.2.2.2
      | 3, 2 => ⟨p.2.1.val, by omega⟩
      | 3, 3 => 3
    have heq_card :
        Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsSemilatticeTable M} =
        Fintype.card {p : Fin 2 × Fin 2 × Fin 4 × Fin 4 //
          IsEquivTable invB (fromParam p) ∧ IsSemilatticeTable (fromParam p)} := by
      refine Fintype.card_congr
        { toFun := fun M => ⟨toParam M, ?_⟩
          invFun := fun p => ⟨fromParam p.1, p.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hM : fromParam (toParam M) = M.1 := by
          funext i j
          fin_cases i <;> fin_cases j <;> simp only [fromParam, toParam, Fin.isValue]
          · exact (M.2.2.2.2 0).symm
          · rfl
          · rfl
          · exact (M.2.1 0 2).symm
          · exact M.2.2.2.1 0 1
          · exact (M.2.2.2.2 1).symm
          · rfl
          · exact (M.2.1 1 2).symm
          · exact M.2.2.2.1 0 2
          · exact M.2.2.2.1 1 2
          · exact (M.2.2.2.2 2).symm
          · rfl
          · rw [← M.2.1 0 2]; exact M.2.2.2.1 0 3
          · rw [← M.2.1 1 2]; exact M.2.2.2.1 1 3
          · exact M.2.2.2.1 2 3
          · exact (M.2.2.2.2 3).symm
        rw [hM]; exact M.2
      · intro M
        apply Subtype.ext
        funext i j
        fin_cases i <;> fin_cases j <;> simp only [fromParam, toParam, Fin.isValue]
        · exact (M.2.2.2.2 0).symm
        · rfl
        · rfl
        · exact (M.2.1 0 2).symm
        · exact M.2.2.2.1 0 1
        · exact (M.2.2.2.2 1).symm
        · rfl
        · exact (M.2.1 1 2).symm
        · exact M.2.2.2.1 0 2
        · exact M.2.2.2.1 1 2
        · exact (M.2.2.2.2 2).symm
        · rfl
        · rw [← M.2.1 0 2]; exact M.2.2.2.1 0 3
        · rw [← M.2.1 1 2]; exact M.2.2.2.1 1 3
        · exact M.2.2.2.1 2 3
        · exact (M.2.2.2.2 3).symm
      · intro p
        apply Subtype.ext
        rcases p with ⟨⟨a, b, c, d⟩, _⟩
        rfl
    rw [heq_card]
    let invBNat : Nat → Nat
      | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2
    let fromParamNat (a b c d : Nat) : Nat → Nat → Nat
      | 0, 0 => 0 | 0, 1 => a | 0, 2 => c | 0, 3 => invBNat c
      | 1, 0 => a | 1, 1 => 1 | 1, 2 => d | 1, 3 => invBNat d
      | 2, 0 => c | 2, 1 => d | 2, 2 => 2 | 2, 3 => b
      | 3, 0 => invBNat c | 3, 1 => invBNat d | 3, 2 => b | _, _ => 3
    let isSemiNat (a b c d : Nat) : Bool :=
      let M := fromParamNat a b c d
      [0, 1, 2, 3].all fun x =>
        [0, 1, 2, 3].all fun y =>
          (M (invBNat x) (invBNat y) == invBNat (M x y)) &&
          (M x y == M y x) &&
          [0, 1, 2, 3].all fun z => M (M x y) z == M x (M y z)
    let allSemiNat : List (Nat × Nat × Nat × Nat) :=
      [0, 1].flatMap fun a =>
        [0, 1].flatMap fun b =>
          [0, 1, 2, 3].flatMap fun c =>
            [0, 1, 2, 3].map fun d => (a, b, c, d)
    have hallSemiNat_nodup : allSemiNat.Nodup := by decide
    have hfilt_len : (allSemiNat.filter fun t => isSemiNat t.1 t.2.1 t.2.2.1 t.2.2.2).length = 6 := by
      decide
    have hinvB_nat : ∀ x : Fin 4, invBNat x.val = (invB x).val := by
      intro x; fin_cases x <;> rfl
    have hfrom_nat : ∀ (p : Fin 2 × Fin 2 × Fin 4 × Fin 4) (x y : Fin 4),
        fromParamNat p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val x.val y.val = (fromParam p x y).val := by
      intro p x y
      fin_cases x <;> fin_cases y <;> simp only [fromParamNat, fromParam, Fin.isValue, hinvB_nat] <;> rfl
    have hisSemiNat_iff : ∀ p : Fin 2 × Fin 2 × Fin 4 × Fin 4,
        isSemiNat p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val = true ↔
        (IsEquivTable invB (fromParam p) ∧ IsSemilatticeTable (fromParam p)) := by
      intro p
      have hmem4 : ∀ n : Nat, n ∈ ([0, 1, 2, 3] : List Nat) ↔ n < 4 := by
        intro n; simp; omega
      have hidem : ∀ i : Fin 4, fromParam p i i = i := by
        intro i; fin_cases i <;> rfl
      simp only [isSemiNat, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, hmem4,
        IsEquivTable, IsSemilatticeTable, IsAssocTable]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_, hidem⟩
        · intro x y
          have hxy := (h x.val x.isLt y.val y.isLt).1.1
          apply Fin.ext
          rw [← hfrom_nat, ← hinvB_nat, ← hinvB_nat, ← hinvB_nat, ← hfrom_nat]
          exact hxy
        · intro x y z
          have hxyz := (h x.val x.isLt y.val y.isLt).2 z.val z.isLt
          apply Fin.ext
          rw [← hfrom_nat, ← hfrom_nat, ← hfrom_nat, ← hfrom_nat]
          exact hxyz
        · intro x y
          have hxy := (h x.val x.isLt y.val y.isLt).1.2
          apply Fin.ext
          rw [← hfrom_nat, ← hfrom_nat]
          exact hxy
      · rintro ⟨heq, hass, hcomm, _⟩ x hx y hy
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hinvB_nat ⟨x, hx⟩, hinvB_nat ⟨y, hy⟩, hfrom_nat p (invB ⟨x, hx⟩) (invB ⟨y, hy⟩),
              hfrom_nat p ⟨x, hx⟩ ⟨y, hy⟩, hinvB_nat]
          exact congrArg Fin.val (heq ⟨x, hx⟩ ⟨y, hy⟩)
        · rw [hfrom_nat p ⟨x, hx⟩ ⟨y, hy⟩, hfrom_nat p ⟨y, hy⟩ ⟨x, hx⟩]
          exact congrArg Fin.val (hcomm ⟨x, hx⟩ ⟨y, hy⟩)
        · intro z hz
          rw [hfrom_nat p ⟨x, hx⟩ ⟨y, hy⟩, hfrom_nat p (fromParam p ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩,
              hfrom_nat p ⟨y, hy⟩ ⟨z, hz⟩, hfrom_nat p ⟨x, hx⟩ (fromParam p ⟨y, hy⟩ ⟨z, hz⟩)]
          exact congrArg Fin.val (hass ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
    rw [← hfilt_len, ← List.toFinset_card_of_nodup (hallSemiNat_nodup.filter _), Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨?_, (hisSemiNat_iff p).mpr hp.2⟩
      simp only [allSemiNat, List.mem_flatMap, List.mem_map]
      exact ⟨p.1.val, by have := p.1.isLt; simp; omega,
             p.2.1.val, by have := p.2.1.isLt; simp; omega,
             p.2.2.1.val, by have := p.2.2.1.isLt; simp; omega,
             p.2.2.2.val, by have := p.2.2.2.isLt; simp; omega, rfl⟩
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨a1, b1, c1, d1⟩
      rcases p2 with ⟨a2, b2, c2, d2⟩
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Prod.ext (Fin.ext heq.2.1) (Prod.ext (Fin.ext heq.2.2.1) (Fin.ext heq.2.2.2)))
    · rintro ⟨a, b, c, d⟩ hmem
      rw [List.mem_toFinset, List.mem_filter] at hmem
      rcases hmem with ⟨hin, hok⟩
      simp only [allSemiNat, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hin
      rcases hin with ⟨a', ha', b', hb', c', hc', d', hd', rfl, rfl, rfl, rfl⟩
      have ha2 : a' < 2 := by simp at ha'; omega
      have hb2 : b' < 2 := by simp at hb'; omega
      have hc4 : c' < 4 := by simp at hc'; omega
      have hd4 : d' < 4 := by simp at hd'; omega
      refine ⟨(⟨a', ha2⟩, ⟨b', hb2⟩, ⟨c', hc4⟩, ⟨d', hd4⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hisSemiNat_iff _).mp hok⟩

/-! ### Exact kernel-checked pure-`Nat` pruned enumeration of the `48` vs `132` associative binary tables -/

private def invANat : Nat → Nat
  | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2

private def invBNat : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2

private lemma invANat_val (x : Fin 4) : invANat x.val = (invA x).val := by
  fin_cases x <;> rfl

private lemma invBNat_val (x : Fin 4) : invBNat x.val = (invB x).val := by
  fin_cases x <;> rfl

private def nth4 : List Nat → Nat → Nat
  | [], _ => 4
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth4 xs n

private lemma nth4_eq_getElem (l : List Nat) (i : Nat) (h : i < l.length) :
    nth4 l i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

private lemma nth4_eq_four_of_ge (l : List Nat) (i : Nat) (h : l.length ≤ i) :
    nth4 l i = 4 := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simpa using h)

/-- Witnessed DFS refutation/enumeration certificate tree for `invA` (48) and `invB` (132). -/
private inductive CertTree where
  | leaf
  | fail (x y z : Nat)
  | br2 (c0 c1 : CertTree)
  | br4 (c0 c1 c2 c3 : CertTree)

private def CertTree.leaves (a : List Nat) : CertTree → List (List Nat)
  | .leaf => [a]
  | .fail _ _ _ => []
  | .br2 c0 c1 => c0.leaves (a ++ [0]) ++ c1.leaves (a ++ [1])
  | .br4 c0 c1 c2 c3 =>
      c0.leaves (a ++ [0]) ++ c1.leaves (a ++ [1]) ++
      c2.leaves (a ++ [2]) ++ c3.leaves (a ++ [3])

private def CertTree.count : CertTree → Nat
  | .leaf => 1
  | .fail _ _ _ => 0
  | .br2 c0 c1 => c0.count + c1.count
  | .br4 c0 c1 c2 c3 => c0.count + c1.count + c2.count + c3.count

private lemma CertTree.leaves_length (a : List Nat) (t : CertTree) :
    (t.leaves a).length = t.count := by
  induction t generalizing a with
  | leaf => rfl
  | fail => rfl
  | br2 c0 c1 ih0 ih1 => simp [CertTree.leaves, CertTree.count, ih0, ih1]
  | br4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp [CertTree.leaves, CertTree.count, ih0, ih1, ih2, ih3]; omega

private lemma CertTree.leaves_prefix (a : List Nat) (t : CertTree) :
    ∀ b ∈ t.leaves a, ∃ s : List Nat, b = a ++ s := by
  induction t generalizing a with
  | leaf =>
    intro b hb
    simp only [CertTree.leaves, List.mem_singleton] at hb
    exact ⟨[], by simp [hb]⟩
  | fail =>
    intro b hb; simp [CertTree.leaves] at hb
  | br2 c0 c1 ih0 ih1 =>
    intro b hb
    simp only [CertTree.leaves, List.mem_append] at hb
    rcases hb with h0 | h1
    · rcases ih0 (a ++ [0]) b h0 with ⟨s, rfl⟩
      exact ⟨0 :: s, by simp⟩
    · rcases ih1 (a ++ [1]) b h1 with ⟨s, rfl⟩
      exact ⟨1 :: s, by simp⟩
  | br4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    intro b hb
    simp only [CertTree.leaves, List.mem_append] at hb
    rcases hb with ((h0 | h1) | h2) | h3
    · rcases ih0 (a ++ [0]) b h0 with ⟨s, rfl⟩; exact ⟨0 :: s, by simp⟩
    · rcases ih1 (a ++ [1]) b h1 with ⟨s, rfl⟩; exact ⟨1 :: s, by simp⟩
    · rcases ih2 (a ++ [2]) b h2 with ⟨s, rfl⟩; exact ⟨2 :: s, by simp⟩
    · rcases ih3 (a ++ [3]) b h3 with ⟨s, rfl⟩; exact ⟨3 :: s, by simp⟩

private lemma CertTree.leaves_ne_of_ne (a : List Nat) (u v : Nat) (huv : u ≠ v)
    (t1 t2 : CertTree) :
    ∀ x ∈ t1.leaves (a ++ [u]), ∀ y ∈ t2.leaves (a ++ [v]), x ≠ y := by
  rintro x hx y hy rfl
  rcases t1.leaves_prefix (a ++ [u]) x hx with ⟨s1, rfl⟩
  rcases t2.leaves_prefix (a ++ [v]) _ hy with ⟨s2, heq⟩
  have h1 : a ++ (u :: s1) = a ++ (v :: s2) := by simpa [List.append_assoc] using heq
  have h2 : u :: s1 = v :: s2 := List.append_cancel_left h1
  exact huv (List.cons.inj h2).1

private lemma CertTree.leaves_nodup (a : List Nat) (t : CertTree) :
    (t.leaves a).Nodup := by
  induction t generalizing a with
  | leaf => simp [CertTree.leaves]
  | fail => simp [CertTree.leaves]
  | br2 c0 c1 ih0 ih1 =>
    simp only [CertTree.leaves]
    exact List.nodup_append.mpr ⟨ih0 _, ih1 _, CertTree.leaves_ne_of_ne a 0 1 (by decide) c0 c1⟩
  | br4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [CertTree.leaves]
    have h01 : (c0.leaves (a ++ [0]) ++ c1.leaves (a ++ [1])).Nodup :=
      List.nodup_append.mpr ⟨ih0 _, ih1 _, CertTree.leaves_ne_of_ne a 0 1 (by decide) c0 c1⟩
    have h012 : (c0.leaves (a ++ [0]) ++ c1.leaves (a ++ [1]) ++ c2.leaves (a ++ [2])).Nodup := by
      refine List.nodup_append.mpr ⟨h01, ih2 _, fun x hx y hy => ?_⟩
      rcases List.mem_append.mp hx with h0 | h1
      · exact CertTree.leaves_ne_of_ne a 0 2 (by decide) c0 c2 x h0 y hy
      · exact CertTree.leaves_ne_of_ne a 1 2 (by decide) c1 c2 x h1 y hy
    refine List.nodup_append.mpr ⟨h012, ih3 _, fun x hx y hy => ?_⟩
    rcases List.mem_append.mp hx with h01' | h2
    · rcases List.mem_append.mp h01' with h0 | h1
      · exact CertTree.leaves_ne_of_ne a 0 3 (by decide) c0 c3 x h0 y hy
      · exact CertTree.leaves_ne_of_ne a 1 3 (by decide) c1 c3 x h1 y hy
    · exact CertTree.leaves_ne_of_ne a 2 3 (by decide) c2 c3 x h2 y hy

private def isFullAssocNat (lookup : List Nat → Nat → Nat → Nat) (a : List Nat) : Bool :=
  [0, 1, 2, 3].all fun x =>
    [0, 1, 2, 3].all fun y =>
      let xy := lookup a x y
      [0, 1, 2, 3].all fun z =>
        let yz := lookup a y z
        lookup a xy z == lookup a x yz

private def CertTree.check (lookup : List Nat → Nat → Nat → Nat) (n k2 : Nat)
    (a : List Nat) : CertTree → Bool
  | .leaf =>
      a.length == n && (a.take k2).all (· < 2) && a.all (· < 4) && isFullAssocNat lookup a
  | .fail x y z =>
      let xy := lookup a x y
      let yz := lookup a y z
      let l := lookup a xy z
      let r := lookup a x yz
      x < 4 && y < 4 && z < 4 && xy < 4 && yz < 4 && l < 4 && r < 4 && (l != r)
  | .br2 c0 c1 =>
      a.length < k2 && a.length < n &&
      c0.check lookup n k2 (a ++ [0]) && c1.check lookup n k2 (a ++ [1])
  | .br4 c0 c1 c2 c3 =>
      a.length < n &&
      c0.check lookup n k2 (a ++ [0]) && c1.check lookup n k2 (a ++ [1]) &&
      c2.check lookup n k2 (a ++ [2]) && c3.check lookup n k2 (a ++ [3])

private lemma CertTree.leaves_sound (lookup : List Nat → Nat → Nat → Nat) (n k2 : Nat)
    (hk2_le : k2 ≤ n) (a : List Nat) (t : CertTree) (hck : t.check lookup n k2 a = true) :
    ∀ b ∈ t.leaves a,
      b.length = n ∧
      (∀ i < k2, nth4 b i < 2) ∧
      (∀ i < n, nth4 b i < 4) ∧
      isFullAssocNat lookup b = true := by
  induction t generalizing a with
  | leaf =>
    intro b hb
    simp only [CertTree.leaves, List.mem_singleton] at hb
    subst hb
    simp only [CertTree.check, Bool.and_eq_true, beq_iff_eq] at hck
    rcases hck with ⟨⟨⟨hlen, hk2⟩, hk4⟩, hass⟩
    refine ⟨hlen, ?_, ?_, hass⟩
    · intro i hi
      have hil : i < b.length := by omega
      rw [nth4_eq_getElem b i hil]
      have hmem : b[i] ∈ b.take k2 := by
        have hi' : i < (b.take k2).length := by simp [hil, hi]
        have hget : (b.take k2)[i]'hi' = b[i] := List.getElem_take
        rw [← hget]
        exact List.getElem_mem hi'
      have := List.all_eq_true.mp hk2 _ hmem
      simpa using this
    · intro i hi
      have hil : i < b.length := by omega
      rw [nth4_eq_getElem b i hil]
      have := List.all_eq_true.mp hk4 _ (List.getElem_mem hil)
      simpa using this
  | fail x y z =>
    intro b hb; simp [CertTree.leaves] at hb
  | br2 c0 c1 ih0 ih1 =>
    simp only [CertTree.check, Bool.and_eq_true] at hck
    rcases hck with ⟨⟨⟨_, _⟩, h0⟩, h1⟩
    intro b hb
    simp only [CertTree.leaves, List.mem_append] at hb
    rcases hb with hb0 | hb1
    · exact ih0 _ h0 b hb0
    · exact ih1 _ h1 b hb1
  | br4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [CertTree.check, Bool.and_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩
    intro b hb
    simp only [CertTree.leaves, List.mem_append] at hb
    rcases hb with ((hb0 | hb1) | hb2) | hb3
    · exact ih0 _ h0 b hb0
    · exact ih1 _ h1 b hb1
    · exact ih2 _ h2 b hb2
    · exact ih3 _ h3 b hb3

private lemma CertTree.leaves_complete (lookup : List Nat → Nat → Nat → Nat) (n k2 : Nat)
    (v : Fin n → Fin 4) (M : Fin 4 → Fin 4 → Fin 4) (hass : IsAssocTable M)
    (hv2 : ∀ i (hi : i < k2) (hn : i < n), (v ⟨i, hn⟩).val < 2)
    (hpref_ok : ∀ (k : Nat) (hk : k ≤ n) (i j : Fin 4),
      let a := (List.finRange k).map (fun r => (v ⟨r.val, by omega⟩).val)
      lookup a i.val j.val = 4 ∨ lookup a i.val j.val = (M i j).val) :
    ∀ (t : CertTree) (k : Nat) (hk : k ≤ n),
      let a := (List.finRange k).map (fun r => (v ⟨r.val, by omega⟩).val)
      t.check lookup n k2 a = true →
      (List.finRange n).map (fun r => (v r).val) ∈ t.leaves a := by
  intro t
  induction t with
  | leaf =>
    intro k hk a hck
    simp only [CertTree.check, Bool.and_eq_true, beq_iff_eq] at hck
    have hkn : k = n := by simpa [a] using hck.1.1.1
    subst hkn
    simp [CertTree.leaves, a]
  | fail x y z =>
    intro k hk a hck
    exfalso
    simp only [CertTree.check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hyz⟩, hl⟩, hr⟩, hne⟩
    have hxy_ne : lookup a x y ≠ 4 := Nat.ne_of_lt hxy
    have hyz_ne : lookup a y z ≠ 4 := Nat.ne_of_lt hyz
    have hl_ne : lookup a (lookup a x y) z ≠ 4 := Nat.ne_of_lt hl
    have hr_ne : lookup a x (lookup a y z) ≠ 4 := Nat.ne_of_lt hr
    have exy : lookup a x y = (M ⟨x, hx⟩ ⟨y, hy⟩).val :=
      (hpref_ok k hk ⟨x, hx⟩ ⟨y, hy⟩).resolve_left hxy_ne
    have eyz : lookup a y z = (M ⟨y, hy⟩ ⟨z, hz⟩).val :=
      (hpref_ok k hk ⟨y, hy⟩ ⟨z, hz⟩).resolve_left hyz_ne
    have el : lookup a (lookup a x y) z = (M (M ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩).val := by
      rw [exy]
      exact (hpref_ok k hk (M ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩).resolve_left (by rw [← exy]; exact hl_ne)
    have er : lookup a x (lookup a y z) = (M ⟨x, hx⟩ (M ⟨y, hy⟩ ⟨z, hz⟩)).val := by
      rw [eyz]
      exact (hpref_ok k hk ⟨x, hx⟩ (M ⟨y, hy⟩ ⟨z, hz⟩)).resolve_left (by rw [← eyz]; exact hr_ne)
    exact hne (by rw [el, er]; exact congrArg Fin.val (hass ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩))
  | br2 c0 c1 ih0 ih1 =>
    intro k hk a hck
    simp only [CertTree.check, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨⟨⟨hk2, hkn⟩, h0⟩, h1⟩
    have hk_lt_n : k < n := by simpa [a] using hkn
    have hk_lt_k2 : k < k2 := by simpa [a] using hk2
    have hv_lt2 : (v ⟨k, hk_lt_n⟩).val < 2 := hv2 k hk_lt_k2 hk_lt_n
    have hcat : ∀ u : Nat, (v ⟨k, hk_lt_n⟩).val = u →
        a ++ [u] = (List.finRange (k + 1)).map (fun r => (v ⟨r.val, by omega⟩).val) := by
      intro u hu
      rw [← hu]
      apply List.ext_getElem
      · simp [a]
      · intro i hi1 hi2
        by_cases hilt : i < k
        · rw [List.getElem_append_left (by simpa [a] using hilt)]; simp [a]
        · have hieq : i = k := by simp [a] at hi1; omega
          subst hieq
          rw [List.getElem_append_right (by simp [a])]; simp [a]
    simp only [CertTree.leaves, List.mem_append]
    have hcases : (v ⟨k, hk_lt_n⟩).val = 0 ∨ (v ⟨k, hk_lt_n⟩).val = 1 := by omega
    rcases hcases with hval | hval
    · left
      rw [hcat 0 hval] at h0 ⊢
      exact ih0 (k + 1) (by omega) h0
    · right
      rw [hcat 1 hval] at h1 ⊢
      exact ih1 (k + 1) (by omega) h1
  | br4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    intro k hk a hck
    simp only [CertTree.check, Bool.and_eq_true, decide_eq_true_eq] at hck
    rcases hck with ⟨⟨⟨⟨hkn, h0⟩, h1⟩, h2⟩, h3⟩
    have hk_lt_n : k < n := by simpa [a] using hkn
    have hv_lt4 : (v ⟨k, hk_lt_n⟩).val < 4 := (v ⟨k, hk_lt_n⟩).isLt
    have hcat : ∀ u : Nat, (v ⟨k, hk_lt_n⟩).val = u →
        a ++ [u] = (List.finRange (k + 1)).map (fun r => (v ⟨r.val, by omega⟩).val) := by
      intro u hu
      rw [← hu]
      apply List.ext_getElem
      · simp [a]
      · intro i hi1 hi2
        by_cases hilt : i < k
        · rw [List.getElem_append_left (by simpa [a] using hilt)]; simp [a]
        · have hieq : i = k := by simp [a] at hi1; omega
          subst hieq
          rw [List.getElem_append_right (by simp [a])]; simp [a]
    simp only [CertTree.leaves, List.mem_append]
    have hcases : (v ⟨k, hk_lt_n⟩).val = 0 ∨ (v ⟨k, hk_lt_n⟩).val = 1 ∨
                  (v ⟨k, hk_lt_n⟩).val = 2 ∨ (v ⟨k, hk_lt_n⟩).val = 3 := by omega
    rcases hcases with hval | hval | hval | hval
    · left; left; left; rw [hcat 0 hval] at h0 ⊢; exact ih0 (k + 1) (by omega) h0
    · left; left; right; rw [hcat 1 hval] at h1 ⊢; exact ih1 (k + 1) (by omega) h1
    · left; right; rw [hcat 2 hval] at h2 ⊢; exact ih2 (k + 1) (by omega) h2
    · right; rw [hcat 3 hval] at h3 ⊢; exact ih3 (k + 1) (by omega) h3

private lemma lookup_step_prefix {n : Nat} (f : Fin n → Fin 4) {k : Nat} (hk : k ≤ n)
    (idx : Nat) (hidx : idx < n) (flip : Bool) (invF : Nat → Nat) (invFin : Fin 4 → Fin 4)
    (hinv : ∀ x : Fin 4, invF x.val = (invFin x).val) :
    let a := (List.finRange k).map (fun r => (f ⟨r.val, by omega⟩).val)
    let v := nth4 a idx
    (if v < 4 then (if flip then invF v else v) else 4) = 4 ∨
    (if v < 4 then (if flip then invF v else v) else 4) =
      (if flip then invFin (f ⟨idx, hidx⟩) else f ⟨idx, hidx⟩).val := by
  dsimp only
  set a := (List.finRange k).map (fun r => (f ⟨r.val, by omega⟩).val)
  have ha_len : a.length = k := by simp [a]
  by_cases hlt : idx < k
  · right
    rw [nth4_eq_getElem a idx (by rw [ha_len]; exact hlt)]
    simp only [a, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have h4 : (f ⟨idx, hidx⟩).val < 4 := (f ⟨idx, hidx⟩).isLt
    rw [if_pos h4]
    cases flip
    · rfl
    · exact hinv (f ⟨idx, hidx⟩)
  · left
    rw [nth4_eq_four_of_ge a idx (by rw [ha_len]; omega)]
    simp

private lemma lookup_step_full {a : List Nat} {n : Nat} (hlt : ∀ i < n, nth4 a i < 4)
    (idx : Nat) (hidx : idx < n) (flip : Bool) (invF : Nat → Nat) (invFin : Fin 4 → Fin 4)
    (hinv : ∀ x : Fin 4, invF x.val = (invFin x).val) :
    let v := nth4 a idx
    (if v < 4 then (if flip then invF v else v) else 4) =
      (if flip then invFin ⟨nth4 a idx % 4, Nat.mod_lt _ (by decide)⟩
               else ⟨nth4 a idx % 4, Nat.mod_lt _ (by decide)⟩).val := by
  dsimp only
  have h4 : nth4 a idx < 4 := hlt idx hidx
  rw [if_pos h4]
  have hfin : (⟨nth4 a idx % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨nth4 a idx, h4⟩ := by
    apply Fin.ext; exact Nat.mod_eq_of_lt h4
  cases flip
  · simp [Nat.mod_eq_of_lt h4]
  · rw [hfin]; exact hinv ⟨nth4 a idx, h4⟩

/-- Pure-`Nat` partial-assignment lookup for `invA` (`4` means unassigned). -/
private def lookupANat (a : List Nat) (i j : Nat) : Nat :=
  let (idx, flip) :=
    match i with
    | 0 => (j, false)
    | 1 => (invANat j, true)
    | 2 => (4 + j, false)
    | _ => (4 + invANat j, true)
  let v := nth4 a idx
  if v < 4 then (if flip then invANat v else v) else 4

private def listToVec8Nat (a : List Nat) : Fin 8 → Fin 4 :=
  fun r => ⟨nth4 a r.val % 4, Nat.mod_lt _ (by decide)⟩

private lemma lookupANat_prefix {v : Fin 8 → Fin 4} {k : Nat} (hk : k ≤ 8) (i j : Fin 4) :
    let a := (List.finRange k).map (fun r => (v ⟨r.val, by omega⟩).val)
    lookupANat a i.val j.val = 4 ∨ lookupANat a i.val j.val = (decodeA v i j).val := by
  intro a
  unfold lookupANat
  fin_cases i <;> fin_cases j <;>
    exact lookup_step_prefix v hk _ (by decide) _ invANat invA invANat_val

private lemma lookupANat_full {a : List Nat}
    (hlt : ∀ i < 8, nth4 a i < 4) (i j : Fin 4) :
    lookupANat a i.val j.val = (decodeA (listToVec8Nat a) i j).val := by
  unfold lookupANat
  fin_cases i <;> fin_cases j <;>
    exact lookup_step_full hlt _ (by decide) _ invANat invA invANat_val

private lemma assoc_of_isFullAssocA {a : List Nat}
    (hlt : ∀ i < 8, nth4 a i < 4) (hok : isFullAssocNat lookupANat a = true) :
    IsAssocTable (decodeA (listToVec8Nat a)) := by
  have hmem4 : ∀ n : Nat, n ∈ ([0, 1, 2, 3] : List Nat) ↔ n < 4 := by intro n; simp; omega
  unfold isFullAssocNat at hok
  simp only [List.all_eq_true, hmem4, beq_iff_eq] at hok
  intro x y z
  have h := hok x.val x.isLt y.val y.isLt z.val z.isLt
  rw [lookupANat_full hlt x y, lookupANat_full hlt y z,
      lookupANat_full hlt (decodeA (listToVec8Nat a) x y) z,
      lookupANat_full hlt x (decodeA (listToVec8Nat a) y z)] at h
  exact Fin.ext h

/-- Pure-`Nat` partial-assignment lookup for `invB` (`4` means unassigned). -/
private def lookupBNat (a : List Nat) (i j : Nat) : Nat :=
  let (idx, flip) :=
    match i, j with
    | 0, 0 => (0, false)
    | 0, 1 => (1, false)
    | 1, 0 => (2, false)
    | 1, 1 => (3, false)
    | 0, 2 => (4, false)
    | 0, 3 => (4, true)
    | 1, 2 => (5, false)
    | 1, 3 => (5, true)
    | 2, 0 => (6, false)
    | 3, 0 => (6, true)
    | 2, 1 => (7, false)
    | 3, 1 => (7, true)
    | 2, 2 => (8, false)
    | 3, 3 => (8, true)
    | 2, 3 => (9, false)
    | _, _ => (9, true)
  let v := nth4 a idx
  if v < 4 then (if flip then invBNat v else v) else 4

private def packB (w : (Fin 4 → Fin 2) × (Fin 6 → Fin 4)) : Fin 10 → Fin 4
  | 0 => ⟨(w.1 0).val, by omega⟩
  | 1 => ⟨(w.1 1).val, by omega⟩
  | 2 => ⟨(w.1 2).val, by omega⟩
  | 3 => ⟨(w.1 3).val, by omega⟩
  | 4 => w.2 0
  | 5 => w.2 1
  | 6 => w.2 2
  | 7 => w.2 3
  | 8 => w.2 4
  | 9 => w.2 5

private def unpackBNat (a : List Nat) : (Fin 4 → Fin 2) × (Fin 6 → Fin 4) :=
  (fun r => ⟨nth4 a r.val % 2, Nat.mod_lt _ (by decide)⟩,
   fun r => ⟨nth4 a (4 + r.val) % 4, Nat.mod_lt _ (by decide)⟩)

private lemma lookupBNat_prefix {w : (Fin 4 → Fin 2) × (Fin 6 → Fin 4)}
    {k : Nat} (hk : k ≤ 10) (i j : Fin 4) :
    let a := (List.finRange k).map (fun r => (packB w ⟨r.val, by omega⟩).val)
    lookupBNat a i.val j.val = 4 ∨ lookupBNat a i.val j.val = (decodeB w i j).val := by
  intro a
  unfold lookupBNat
  fin_cases i <;> fin_cases j <;>
    exact lookup_step_prefix (packB w) hk _ (by decide) _ invBNat invB invBNat_val

private lemma lookupBNat_full {a : List Nat}
    (hlt2 : ∀ i < 4, nth4 a i < 2)
    (hlt4 : ∀ i < 10, nth4 a i < 4) (i j : Fin 4) :
    lookupBNat a i.val j.val = (decodeB (unpackBNat a) i j).val := by
  have h02m : ∀ r : Fin 4,
      (if nth4 a r.val < 4 then (if false = true then invBNat (nth4 a r.val) else nth4 a r.val) else 4) =
      nth4 a r.val % 2 := by
    intro r
    rw [if_pos (hlt4 r.val (by omega)), if_neg (by decide), Nat.mod_eq_of_lt (hlt2 r.val r.isLt)]
  unfold lookupBNat
  fin_cases i <;> fin_cases j <;> dsimp only [decodeB, unpackBNat]
  all_goals
    first
    | exact h02m 0
    | exact h02m 1
    | exact h02m 2
    | exact h02m 3
    | exact lookup_step_full hlt4 _ (by decide) _ invBNat invB invBNat_val

private lemma assoc_of_isFullAssocB {a : List Nat}
    (hlt2 : ∀ i < 4, nth4 a i < 2)
    (hlt4 : ∀ i < 10, nth4 a i < 4) (hok : isFullAssocNat lookupBNat a = true) :
    IsAssocTable (decodeB (unpackBNat a)) := by
  have hmem4 : ∀ n : Nat, n ∈ ([0, 1, 2, 3] : List Nat) ↔ n < 4 := by intro n; simp; omega
  unfold isFullAssocNat at hok
  simp only [List.all_eq_true, hmem4, beq_iff_eq] at hok
  intro x y z
  have h := hok x.val x.isLt y.val y.isLt z.val z.isLt
  rw [lookupBNat_full hlt2 hlt4 x y, lookupBNat_full hlt2 hlt4 y z,
      lookupBNat_full hlt2 hlt4 (decodeB (unpackBNat a) x y) z,
      lookupBNat_full hlt2 hlt4 x (decodeB (unpackBNat a) y z)] at h
  exact Fin.ext h

private def certTreeA : CertTree :=
  (.br4 (.br4 (.br4 (.br4 (.br4 (.br4 (.br4 (.br4 .leaf (.fail 2 3 0) (.fail 2 3 2) (.fail 2 2 3))
  (.fail 2 2 0) (.br4 .leaf (.fail 2 2 3) .leaf (.fail 2 3 0)) (.fail 2 2 0)) (.br4 (.fail 2 2 1)
  (.fail 2 2 0) (.br4 (.fail 2 3 1) (.fail 2 3 0) .leaf .leaf) (.br4 (.fail 2 2 2) (.fail 2 2 2)
  (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 1 0) (.fail 2 1 0)) (.br4 (.br4 (.fail 2 2 1) (.fail 2 2 0)
  (.fail 2 2 0) (.fail 2 2 0)) (.br4 (.fail 2 2 0) (.br4 (.fail 2 3 0) .leaf (.fail 2 3 2) (.fail 2
  2 3)) (.br4 (.fail 2 2 3) .leaf .leaf (.fail 2 3 0)) (.fail 2 2 0)) (.fail 2 1 0) (.fail 2 1 0))
  (.br4 (.fail 2 0 1) (.fail 2 0 1) (.br4 (.fail 2 0 2) (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0
  3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2 0 1)) (.fail 2 0 1)) (.fail 0 0 3) (.fail 0 0 3)
  (.fail 0 1 3)) (.fail 0 0 2) (.br4 (.fail 0 1 2) (.fail 0 0 3) (.br4 (.br4 (.br4 (.fail 2 0 2)
  (.fail 0 2 2) (.br4 (.fail 0 3 2) (.fail 0 2 3) .leaf (.fail 0 2 3)) (.fail 0 2 2)) (.fail 0 2 1)
  (.fail 0 3 0) (.fail 0 2 1)) (.fail 0 2 0) (.br4 (.fail 0 3 0) (.fail 0 2 1) (.br4 (.br4 .leaf
  (.fail 0 2 3) (.fail 0 3 2) (.fail 0 2 3)) (.fail 0 2 2) (.br4 (.fail 0 3 2) (.fail 0 2 3) .leaf
  (.fail 0 2 3)) (.fail 0 2 2)) (.fail 0 2 1)) (.fail 0 2 0)) (.br4 (.fail 0 3 1) (.fail 0 2 0)
  (.br4 (.fail 0 3 0) (.fail 0 2 1) (.br4 (.fail 0 3 3) (.fail 0 2 2) (.br4 (.fail 0 3 2) (.fail 0 2
  3) .leaf .leaf) (.br4 (.fail 0 3 2) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 1))
  (.fail 2 0 1))) (.br4 (.fail 0 0 2) (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 3 1) (.br4 (.fail 0
  2 0) (.br4 (.fail 0 3 3) (.fail 2 1 2) (.br4 (.fail 0 2 2) (.fail 0 2 2) .leaf (.fail 0 2 2))
  (.fail 0 3 3)) (.fail 0 2 0) (.fail 0 2 0)) (.br4 (.fail 0 2 0) (.fail 0 2 0) (.br4 (.fail 0 3 3)
  (.br4 (.fail 0 2 2) .leaf (.fail 0 2 2) (.fail 0 2 2)) (.br4 (.fail 0 2 2) (.fail 0 2 2) .leaf
  (.fail 0 2 2)) (.fail 0 3 3)) (.fail 0 2 0)) (.fail 0 3 1)))) (.br4 (.br4 (.br4 (.br4 (.fail 0 2
  1) (.br4 (.fail 0 3 3) (.fail 0 2 2) (.br4 (.fail 0 3 2) (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 0
  3 2) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.fail 0 2 0) (.fail
  0 3 1) (.fail 0 3 1)) (.br4 (.br4 (.fail 0 2 1) (.br4 (.br4 (.fail 0 2 3) .leaf (.fail 0 2 3)
  (.fail 2 2 3)) (.fail 0 2 2) (.br4 (.fail 0 2 3) .leaf (.fail 0 2 3) .leaf) (.fail 0 2 2)) (.fail
  0 2 1) (.fail 2 0 1)) (.fail 0 2 0) (.br4 (.fail 0 2 1) (.fail 2 1 0) (.fail 0 2 1) (.br4 (.fail 2
  0 2) (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 2 0 3) (.fail 0 2 3) .leaf) (.fail 0 2 2))) (.fail 0
  2 0)) (.fail 0 0 3) (.fail 0 1 2)) (.br4 (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 0 2 2) (.br4 .leaf
  (.fail 0 2 3) (.fail 0 2 3) (.fail 2 2 3)) (.br4 .leaf (.fail 0 2 3) (.fail 0 2 3) .leaf) (.fail 0
  2 2)) (.fail 2 0 1) (.fail 0 2 1)) (.fail 0 2 0) (.fail 0 2 0) (.br4 (.fail 0 2 1) (.fail 2 0 0)
  (.br4 (.fail 0 2 2) (.fail 2 0 3) (.br4 (.fail 2 0 2) (.fail 0 2 3) (.fail 0 2 3) .leaf) (.fail 0
  2 2)) (.fail 0 2 1))) (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 0 3 3) (.fail 0 2 2) (.fail 0 2 2)
  (.fail 0 2 2)) (.fail 0 3 0) (.fail 0 3 0)) (.fail 0 2 0) (.fail 0 2 0) (.fail 0 2 0)) (.fail 0 0
  3) (.fail 0 1 2)) (.br4 (.fail 0 1 3) (.fail 0 1 3) (.fail 0 1 2) (.br4 (.br4 (.fail 2 0 1) (.br4
  (.fail 2 0 2) (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) (.fail 2 0 3) .leaf) (.fail 2 0 2))
  (.fail 2 0 1) (.fail 2 0 1)) (.fail 2 0 0) (.br4 (.fail 2 1 0) (.fail 2 1 0) (.br4 (.fail 2 2 1)
  (.fail 2 2 0) (.br4 (.fail 2 2 3) (.fail 2 2 3) .leaf .leaf) (.br4 (.fail 2 2 2) (.fail 2 2 2)
  (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.br4 (.fail 2 1 2) .leaf (.fail 2 1 2) (.fail 2 1 2)) (.fail
  2 2 0) (.br4 (.fail 2 1 2) (.fail 2 1 2) (.fail 2 1 2) .leaf) (.fail 2 2 0))) (.br4 (.fail 2 0 0)
  (.fail 2 0 0) (.br4 (.fail 2 2 1) (.br4 .leaf (.fail 2 0 2) (.fail 2 0 2) (.fail 2 0 2)) (.br4
  (.fail 2 0 2) (.fail 2 0 2) (.fail 2 0 2) .leaf) (.fail 2 2 1)) (.fail 2 0 0)))) (.fail 0 1 3))
  (.br4 (.fail 0 0 1) (.fail 0 0 1) (.br4 (.br4 (.br4 (.fail 0 1 1) (.fail 0 1 1) (.br4 (.fail 0 1
  2) (.fail 0 1 2) (.br4 .leaf (.fail 0 1 3) (.fail 0 1 3) (.fail 0 1 3)) (.fail 0 1 2)) (.fail 0 1
  1)) (.fail 0 1 0) (.fail 0 1 0) (.fail 0 1 0)) (.fail 0 0 3) (.br4 (.fail 0 1 0) (.fail 0 1 0)
  (.br4 (.fail 0 1 1) (.fail 0 1 1) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.br4 (.fail 0 1 3) (.fail 0 1
  3) .leaf (.fail 0 1 3)) (.fail 0 1 2)) (.fail 0 1 1)) (.fail 0 1 0)) (.br4 (.fail 0 1 0) (.fail 0
  1 0) (.fail 0 1 0) (.br4 (.fail 0 1 1) (.fail 0 1 1) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.br4
  (.fail 0 1 3) (.fail 0 1 3) (.fail 0 1 3) .leaf) (.fail 0 1 2)) (.fail 0 1 1)))) (.fail 0 0 1))
  (.br4 (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.br4 (.fail 0 1 1) (.fail 0 1 1) (.br4
  (.fail 0 1 0) (.br4 (.fail 0 1 3) (.fail 0 1 3) (.br4 (.fail 0 1 2) .leaf (.fail 0 1 2) (.fail 0 1
  2)) (.fail 0 1 3)) (.fail 0 1 0) (.fail 0 1 0)) (.fail 0 1 1))) (.fail 0 0 2) (.br4 (.fail 0 0 1)
  (.fail 0 0 1) (.fail 0 0 1) (.br4 (.fail 0 1 1) (.fail 0 1 1) (.br4 (.fail 0 1 0) (.fail 0 1 0)
  (.fail 0 1 0) (.br4 (.fail 0 1 3) (.fail 0 1 3) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.fail 0 1 2)
  .leaf) (.fail 0 1 3))) (.fail 0 1 1))) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.br4
  (.fail 0 1 1) (.fail 0 1 1) (.br4 (.fail 0 1 0) (.fail 0 1 0) (.br4 (.fail 0 1 3) (.fail 0 1 3)
  (.br4 (.fail 0 1 2) (.fail 0 1 2) .leaf (.fail 0 1 2)) (.fail 0 1 3)) (.fail 0 1 0)) (.fail 0 1
  1))))) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 1 0) (.fail 0
  1 0) (.br4 (.br4 (.br4 (.br4 (.br4 (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 0 3) (.fail 0 0 3)
  .leaf (.fail 0 0 3)) (.fail 0 0 2)) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1)) (.fail 0 0 0)
  (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 1 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4
  (.fail 0 1 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 1 0) (.fail 0 0 0) (.fail
  0 0 0) (.fail 0 0 0))) (.br4 (.br4 (.fail 0 0 0) (.fail 0 1 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4
  (.fail 0 0 0) (.fail 0 2 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 1 0) (.fail
  0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 1 0) (.fail 0 0 0) (.fail 0 0 0))) (.br4 (.br4
  (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail
  0 1 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.br4
  (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 0 3) (.fail 0 0 3) .leaf (.fail 0 0 3)) (.fail 0 0 2))
  (.fail 0 0 1)) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 0) (.fail 0 0 0)))
  (.br4 (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 0)) (.br4 (.fail 0 0 0) (.fail 0
  0 0) (.fail 0 0 0) (.fail 0 1 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 0))
  (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 3 1)))) (.br4 (.br4 (.br4 (.fail 0 1 1)
  (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.br4 (.fail 0 0 1) (.br4 (.fail 0 0 2) (.fail 0
  0 2) (.br4 (.fail 0 0 3) (.fail 0 0 3) (.fail 0 0 3) .leaf) (.fail 0 0 2)) (.fail 0 0 1) (.fail 0
  0 1)) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 1 1) (.fail 0 0 0) (.fail 0 0 0)
  (.fail 0 0 0)) (.br4 (.fail 0 1 1) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0))) (.br4 (.br4 (.fail
  0 0 0) (.fail 0 2 0) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 1 1) (.fail 0 0 0)
  (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 1 1) (.fail 0 0 0) (.fail 0 0 0)) (.br4 (.fail 0 0 0)
  (.fail 0 1 1) (.fail 0 0 0) (.fail 0 0 0))) (.br4 (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 1)
  (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 1) (.fail 0 0 0)) (.br4 (.fail 0 0 0)
  (.fail 0 0 0) (.fail 0 1 1) (.fail 0 0 0)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.br4 (.fail 0 0 1)
  (.fail 0 0 1) (.fail 0 0 1) (.br4 (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 0 3) (.fail 0 0 3)
  (.fail 0 0 3) .leaf) (.fail 0 0 2))) (.fail 0 0 0))) (.br4 (.br4 (.fail 0 0 0) (.fail 0 0 0)
  (.fail 0 0 0) (.fail 0 1 1)) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 1)) (.br4
  (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 2 0) (.fail 0
  0 1))) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.fail 0 0 0) (.fail 0 1 1))))) (.br4 (.fail 0 1 0)
  (.fail 0 1 0) (.br4 (.br4 (.br4 (.fail 0 0 1) (.fail 0 1 0) (.fail 0 0 1) (.fail 0 0 1)) (.br4
  (.fail 0 0 1) (.fail 0 2 0) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 1 0) (.fail
  0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 1 0) (.fail 0 0 1) (.fail 0 0 1))) (.br4 (.br4
  (.br4 (.fail 0 0 0) (.br4 (.fail 0 0 3) (.fail 0 0 3) (.br4 (.fail 0 0 2) (.fail 0 0 2) (.fail 0 0
  2) .leaf) (.fail 0 0 3)) (.fail 0 0 0) (.fail 0 0 0)) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1))
  (.br4 (.fail 0 1 0) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 1 0) (.fail 0 0 1)
  (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 1 0) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1))) (.br4
  (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 0)) (.br4 (.fail 0 0 1) (.fail 0 0 1)
  (.fail 0 0 1) (.fail 0 1 0)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 0)) (.br4
  (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.br4 (.fail 0 0 3)
  (.fail 0 0 3) (.br4 (.fail 0 0 2) (.fail 0 0 2) (.fail 0 0 2) .leaf) (.fail 0 0 3)) (.fail 0 0
  0)))) (.br4 (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 0) (.fail 0 0 1)) (.br4 (.fail 0 0 1)
  (.fail 0 0 1) (.fail 0 1 0) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.br4 (.fail 0 0 0)
  (.fail 0 0 0) (.fail 0 0 0) (.fail 0 2 0)) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail
  0 1 0) (.fail 0 0 1)))) (.br4 (.br4 (.br4 (.fail 0 0 1) (.br4 (.fail 0 0 0) (.br4 (.fail 0 0 3)
  (.fail 0 0 3) (.br4 (.fail 0 0 2) (.fail 0 0 2) .leaf (.fail 0 0 2)) (.fail 0 0 3)) (.fail 0 0 0)
  (.fail 0 0 0)) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 1 1) (.fail 0 0 1) (.fail 0 0 1) (.fail
  0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 1)) (.br4 (.fail 0 0 1) (.fail
  0 0 1) (.fail 0 1 1) (.fail 0 0 1))) (.br4 (.br4 (.fail 0 0 1) (.fail 0 1 1) (.fail 0 0 1) (.fail
  0 0 1)) (.br4 (.fail 0 2 0) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail
  0 0 1) (.fail 0 0 1) (.fail 0 1 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 1) (.fail 0 0
  1))) (.br4 (.br4 (.fail 0 0 1) (.fail 0 1 1) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 1 1)
  (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.fail
  0 2 0)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 1) (.fail 0 0 1))) (.br4 (.br4 (.fail 0 0 1)
  (.fail 0 1 1) (.fail 0 0 1) (.fail 0 0 1)) (.br4 (.fail 0 1 1) (.fail 0 0 1) (.fail 0 0 1) (.fail
  0 0 1)) (.br4 (.fail 0 0 1) (.fail 0 0 1) (.fail 0 0 1) (.fail 0 1 1)) (.br4 (.fail 0 0 1) (.fail
  0 0 1) (.br4 (.fail 0 0 0) (.fail 0 0 0) (.br4 (.fail 0 0 3) (.fail 0 0 3) (.br4 (.fail 0 0 2)
  (.fail 0 0 2) .leaf (.fail 0 0 2)) (.fail 0 0 3)) (.fail 0 0 0)) (.fail 0 0 1))))))

private def certTreeB : CertTree :=
  (.br2 (.br2 (.br2 (.br2 (.br4 (.br4 (.br4 (.br4 (.br4 (.br4 .leaf .leaf (.fail 2 3 2) (.fail 2 2
  3)) (.br4 .leaf .leaf (.fail 2 2 3) (.fail 2 2 3)) (.br4 .leaf (.fail 2 2 3) .leaf .leaf) (.br4
  (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 2 2 1) (.fail 2 2 1) (.br4
  (.fail 2 3 1) (.fail 2 3 1) .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail 2
  2 2))) (.fail 2 1 1) (.fail 2 1 1)) (.fail 2 0 0) (.br4 (.fail 2 0 1) (.fail 2 0 1) (.br4 (.fail 2
  0 2) (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2
  0 1)) (.fail 2 0 0)) (.br4 (.br4 (.br4 (.fail 1 2 2) (.fail 1 2 2) (.br4 (.fail 1 2 3) (.fail 1 2
  3) .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 1 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 1 2
  2) (.fail 1 2 2) (.br4 (.fail 1 2 3) (.fail 1 2 3) .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 1 2 3)
  (.fail 2 2 2) (.fail 2 2 2))) (.fail 1 2 1) (.fail 1 2 1)) (.fail 2 0 0) (.fail 1 2 0) (.fail 1 2
  0)) (.fail 1 1 2) (.fail 1 1 2)) (.fail 0 0 2) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.br4 (.br4 (.br4
  (.fail 2 0 2) (.fail 0 2 2) (.br4 (.fail 2 0 3) (.fail 0 2 3) (.fail 2 0 3) .leaf) (.fail 2 0 2))
  (.fail 0 2 1) (.fail 2 1 1) (.fail 2 1 1)) (.fail 0 2 0) (.br4 (.fail 2 0 1) (.fail 0 2 1) (.br4
  (.br4 (.fail 2 2 3) (.fail 0 2 3) (.fail 2 2 3) (.fail 2 3 2)) (.fail 0 2 2) (.br4 (.fail 2 2 3)
  (.fail 0 2 3) .leaf .leaf) (.br4 .leaf (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 1))
  (.fail 2 0 0)) (.fail 0 1 2)) (.fail 0 0 2)) (.br4 (.br4 (.br4 (.br4 (.br4 (.br4 .leaf (.fail 1 2
  3) (.fail 2 3 2) (.fail 2 2 3)) (.fail 1 2 2) (.br4 .leaf (.fail 1 2 3) .leaf .leaf) (.br4 (.fail
  2 2 3) (.fail 1 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 1 2 1) (.br4 (.br4 .leaf (.fail 1 2 3)
  (.fail 2 1 3) (.fail 2 1 3)) (.fail 1 2 2) (.fail 2 1 2) (.fail 2 1 2)) (.fail 2 1 1)) (.fail 1 2
  0) (.br4 (.fail 2 0 1) (.fail 1 2 1) (.br4 (.fail 2 0 2) (.fail 1 2 2) (.br4 (.fail 2 0 3) (.fail
  1 2 3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2 0 1)) (.fail 2 0 0)) (.br4 (.br4 (.fail 1 2 1)
  (.br4 (.fail 1 2 2) (.br4 (.fail 1 2 3) .leaf (.fail 2 3 2) (.fail 2 2 3)) (.br4 (.fail 1 2 3)
  .leaf .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 1
  2 2) (.fail 2 1 2) (.br4 (.fail 1 2 3) (.fail 2 1 3) .leaf (.fail 2 1 3)) (.fail 2 1 2)) (.fail 2
  1 1)) (.fail 1 2 0) (.fail 1 2 0) (.fail 1 2 0)) (.br4 (.br4 (.br4 (.br4 .leaf (.fail 2 1 3)
  (.fail 2 1 3) (.fail 2 1 3)) (.fail 2 1 2) (.fail 2 1 2) (.fail 2 1 2)) (.br4 (.fail 2 1 2) (.fail
  2 1 2) (.br4 (.fail 2 1 3) (.fail 2 1 3) (.fail 2 1 3) .leaf) (.fail 2 1 2)) (.br4 (.br4 .leaf
  (.fail 2 2 3) (.fail 2 3 2) (.fail 2 2 3)) (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 3) (.fail
  2 3 2)) (.br4 .leaf (.fail 2 2 3) .leaf .leaf) (.br4 (.fail 2 2 3) .leaf (.fail 2 2 2) (.fail 2 2
  2))) (.fail 2 1 1)) (.fail 2 0 0) (.br4 (.fail 2 0 1) (.fail 2 0 1) (.br4 (.fail 2 0 2) (.fail 2 0
  2) (.br4 (.fail 2 0 3) (.fail 2 0 3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2 0 1)) (.fail 2 0
  0)) (.fail 1 1 2)) (.fail 0 0 2) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.br4 (.br4 (.br4 (.fail 2 0 2)
  (.fail 0 2 2) (.br4 (.fail 2 0 3) (.fail 0 2 3) (.fail 2 0 3) .leaf) (.fail 2 0 2)) (.fail 0 2 1)
  (.br4 (.fail 2 0 2) (.fail 0 2 2) (.br4 (.fail 2 0 3) (.fail 0 2 3) (.fail 2 0 3) .leaf) (.fail 2
  0 2)) (.fail 2 1 1)) (.fail 0 2 0) (.br4 (.fail 2 0 1) (.fail 0 2 1) (.br4 (.br4 (.fail 2 2 3)
  (.fail 0 2 3) (.fail 2 2 3) (.fail 2 3 2)) (.fail 0 2 2) (.br4 (.fail 2 2 3) (.fail 0 2 3) .leaf
  .leaf) (.br4 .leaf (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 1)) (.fail 2 0 0))
  (.fail 0 1 2)) (.fail 0 0 2))) (.br2 (.fail 1 0 1) (.br4 (.br4 (.fail 1 0 2) (.br4 (.br4 (.br4
  (.br4 .leaf (.fail 2 3 0) (.fail 2 3 2) (.fail 2 2 3)) (.fail 2 2 0) (.br4 .leaf (.fail 2 2 3)
  .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 2 2 1)
  (.fail 2 2 0) (.br4 (.fail 2 3 1) (.fail 2 3 0) .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 2 2 3)
  (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 1 0) (.fail 2 1 0)) (.br4 (.br4 (.fail 2 2 1) (.fail 2 2 0)
  (.fail 2 2 0) (.fail 2 2 0)) (.br4 (.fail 2 2 0) (.br4 (.fail 2 3 0) .leaf (.fail 2 3 2) (.fail 2
  2 3)) (.br4 (.fail 2 2 3) .leaf .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 2)
  (.fail 2 2 2))) (.fail 2 1 0) (.fail 2 1 0)) (.br4 (.fail 2 0 1) (.fail 2 0 1) (.br4 (.fail 2 0 2)
  (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2 0 1))
  (.fail 2 0 0)) (.fail 1 0 2) (.fail 1 0 2)) (.fail 0 0 2) (.br4 (.fail 0 1 2) (.fail 0 1 2) (.br4
  (.fail 1 2 0) (.fail 0 2 0) (.br4 (.fail 1 2 1) (.fail 0 2 1) (.br4 (.fail 1 2 2) (.fail 0 2 2)
  (.br4 (.fail 1 2 3) (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 0 2 3) (.fail 2 2 2)
  (.fail 2 2 2))) (.fail 2 0 1)) (.fail 2 0 0)) (.fail 0 1 2)) (.fail 0 0 2)))) (.br2 (.br2 (.fail 1
  0 1) (.br4 (.br4 (.br4 (.br4 (.fail 0 2 1) (.br4 (.br4 .leaf (.fail 0 2 3) (.fail 2 3 2) (.fail 2
  2 3)) (.fail 0 2 2) (.br4 .leaf (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 0 2 3)
  (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.fail 0 2 0) (.br4 (.fail 0 2 1)
  (.fail 2 1 0) (.fail 0 2 1) (.fail 0 2 1)) (.fail 2 0 0)) (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 1
  2 2) (.fail 0 2 2) (.br4 (.fail 1 2 3) (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 0 2
  3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.fail 0 2 0) (.fail 1 2 0) (.fail 1
  2 0)) (.fail 0 1 2) (.fail 0 1 2)) (.br4 (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 1 2 2) (.fail 0 2
  2) (.fail 0 2 2) (.fail 0 2 2)) (.fail 1 2 1) (.fail 1 2 1)) (.fail 0 2 0) (.fail 0 2 0) (.fail 0
  2 0)) (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 0 2 2) (.br4 (.fail 0 2 3) .leaf (.fail 2 3 2) (.fail
  2 2 3)) (.br4 (.fail 0 2 3) .leaf .leaf .leaf) (.br4 (.fail 0 2 3) (.fail 2 2 3) (.fail 2 2 2)
  (.fail 2 2 2))) (.fail 2 0 1) (.fail 2 0 1)) (.fail 0 2 0) (.fail 0 2 0) (.fail 0 2 0)) (.fail 0 1
  2) (.fail 0 1 2)) (.br4 (.fail 1 0 2) (.fail 1 0 2) (.br4 (.br4 (.fail 2 0 1) (.br4 (.fail 2 0 2)
  (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) (.fail 2 0 3) .leaf) (.fail 2 0 2)) (.fail 2 0 1)
  (.fail 2 0 1)) (.fail 2 0 0) (.br4 (.fail 2 1 0) (.fail 2 1 0) (.br4 (.fail 2 2 1) (.fail 2 2 0)
  (.br4 (.fail 2 2 3) (.fail 2 2 3) .leaf .leaf) (.br4 (.fail 2 3 1) (.fail 2 3 0) (.fail 2 2 2)
  (.fail 2 2 2))) (.fail 2 1 0)) (.fail 2 0 0)) (.fail 1 0 2)) (.fail 0 0 2))) (.br2 (.br4 (.br4
  (.fail 1 0 2) (.br4 (.br4 (.fail 0 2 1) (.br4 (.br4 .leaf (.fail 0 2 3) (.fail 2 3 2) (.fail 2 2
  3)) (.fail 0 2 2) (.br4 .leaf (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 0 2 3) (.fail
  2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.fail 0 2 0) (.br4 (.fail 0 2 1) (.fail 2 1
  1) (.fail 0 2 1) (.fail 0 2 1)) (.fail 2 0 0)) (.fail 0 1 2) (.fail 0 1 2)) (.br4 (.br4 (.fail 0 2
  0) (.br4 (.br4 (.br4 .leaf (.fail 0 2 3) (.fail 0 2 3) (.fail 0 2 3)) (.fail 0 2 2) (.fail 0 2 2)
  (.fail 0 2 2)) (.fail 0 2 1) (.fail 0 2 1) (.fail 0 2 1)) (.br4 (.fail 2 1 1) (.fail 0 2 1) (.fail
  0 2 1) (.fail 0 2 1)) (.fail 2 0 0)) (.fail 1 0 2) (.fail 0 1 2) (.fail 0 1 2)) (.br4 (.fail 1 1
  2) (.fail 1 1 2) (.br4 (.fail 1 2 0) (.fail 1 2 0) (.br4 (.fail 1 2 1) (.fail 1 2 1) (.br4 (.fail
  1 2 2) (.fail 1 2 2) (.br4 (.fail 1 2 3) (.fail 1 2 3) .leaf .leaf) (.br4 (.fail 1 2 3) (.fail 1 2
  3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 1 2 2) (.fail 1 2 2) (.br4 (.fail 1 2 3) (.fail 1 2
  3) (.fail 2 1 2) .leaf) (.br4 (.fail 1 2 3) (.fail 1 2 3) (.fail 2 2 2) (.fail 2 1 2)))) (.fail 2
  0 0)) (.br4 (.fail 1 2 0) (.fail 1 2 0) (.br4 (.fail 1 2 1) (.fail 1 2 1) (.br4 (.fail 2 2 1)
  (.fail 2 2 1) (.br4 (.fail 1 2 2) (.fail 1 2 2) .leaf (.fail 1 2 2)) (.br4 (.fail 1 2 2) (.fail 1
  2 2) (.fail 1 2 2) (.fail 2 2 2))) (.br4 (.br4 (.fail 1 2 2) .leaf (.fail 1 2 2) (.fail 1 2 2))
  (.br4 .leaf (.fail 1 2 2) (.fail 1 2 2) (.fail 1 2 2)) (.fail 2 1 3) (.fail 2 1 3))) (.fail 2 0
  0))) (.fail 0 0 2)) (.br4 (.br4 (.fail 1 0 2) (.br4 (.br4 (.fail 0 2 1) (.br4 (.br4 .leaf (.fail 0
  2 3) (.fail 2 3 2) (.fail 2 2 3)) (.fail 0 2 2) (.br4 .leaf (.fail 0 2 3) .leaf .leaf) (.br4
  (.fail 2 2 3) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.fail 0 2
  0) (.br4 (.fail 0 2 1) (.br4 (.fail 2 0 2) (.fail 0 2 2) (.br4 (.fail 2 0 3) (.fail 0 2 3) .leaf
  (.fail 2 0 3)) (.fail 2 0 2)) (.fail 0 2 1) (.fail 0 2 1)) (.fail 2 0 0)) (.fail 0 1 2) (.fail 0 1
  2)) (.br4 (.fail 1 0 2) (.br4 (.fail 0 2 0) (.br4 (.fail 0 2 1) (.br4 (.fail 0 2 2) (.br4 (.fail 0
  2 3) .leaf (.fail 2 3 2) (.fail 2 2 3)) (.br4 (.fail 0 2 3) .leaf .leaf .leaf) (.br4 (.fail 0 2 3)
  (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 1) (.fail 2 0 1)) (.br4 (.fail 0 2 1) (.br4
  (.fail 0 2 2) (.br4 (.fail 0 2 3) .leaf (.fail 2 0 3) (.fail 2 0 3)) (.fail 2 0 2) (.fail 2 0 2))
  (.br4 (.fail 0 2 2) (.fail 2 0 2) (.br4 (.fail 0 2 3) (.fail 2 0 3) .leaf (.fail 2 0 3)) (.fail 2
  0 2)) (.fail 2 1 1)) (.fail 2 0 0)) (.fail 0 1 2) (.fail 0 1 2)) (.br4 (.fail 1 1 2) (.br4 (.br4
  (.fail 2 0 1) (.br4 (.fail 2 0 2) (.fail 2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) (.fail 2 0 3)
  .leaf) (.fail 2 0 2)) (.fail 2 0 1) (.fail 2 0 1)) (.br4 (.fail 2 0 1) (.br4 (.fail 2 0 2) (.br4
  (.fail 2 0 3) .leaf (.fail 2 0 3) (.fail 2 0 3)) (.fail 2 0 2) (.fail 2 0 2)) (.fail 2 0 1) (.fail
  2 0 1)) (.br4 (.fail 2 1 1) (.br4 (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 3) (.fail 2 3 2))
  (.br4 (.fail 2 2 3) .leaf (.fail 2 3 2) (.fail 2 2 3)) (.br4 (.fail 2 2 3) .leaf .leaf .leaf)
  (.br4 .leaf (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.br4 (.fail 2 1 2) (.fail 2 1 2) (.br4
  (.fail 2 1 3) (.fail 2 1 3) .leaf (.fail 2 1 3)) (.fail 2 1 2)) (.fail 2 1 1)) (.fail 2 0 0))
  (.br4 (.fail 1 2 0) (.br4 (.fail 1 2 1) (.br4 (.fail 1 2 2) (.fail 2 0 2) (.br4 (.fail 1 2 3)
  (.fail 2 0 3) (.fail 2 0 3) .leaf) (.fail 2 0 2)) (.fail 2 0 1) (.fail 2 0 1)) (.br4 (.fail 1 2 1)
  (.br4 (.fail 1 2 2) (.fail 2 1 2) (.br4 (.fail 1 2 3) (.fail 2 1 3) (.fail 2 1 3) .leaf) (.fail 2
  1 2)) (.br4 (.fail 1 2 2) (.br4 (.fail 1 2 3) (.fail 2 2 3) (.fail 2 2 3) (.fail 2 3 2)) (.br4
  (.fail 1 2 3) (.fail 2 2 3) .leaf .leaf) (.br4 (.fail 1 2 3) .leaf (.fail 2 2 2) (.fail 2 2 2)))
  (.fail 2 1 1)) (.fail 2 0 0)) (.fail 1 1 2)) (.fail 0 0 2))))) (.br2 (.br2 (.br2 (.fail 0 0 1)
  (.br4 (.br4 (.fail 0 0 2) (.br4 (.br4 (.fail 0 2 1) (.br4 (.fail 0 2 2) (.br4 (.fail 0 2 3) .leaf
  (.fail 2 3 2) (.fail 2 2 3)) (.br4 (.fail 0 2 3) .leaf .leaf .leaf) (.br4 (.fail 0 2 3) (.fail 2 2
  3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 0) (.fail 2 0 0)) (.fail 0 2 0) (.fail 0 2 0) (.fail 0
  2 0)) (.fail 0 0 2) (.fail 0 0 2)) (.br4 (.br4 (.fail 0 2 0) (.br4 (.br4 (.fail 0 2 2) (.br4
  (.fail 0 2 3) .leaf (.fail 0 2 3) (.fail 0 2 3)) (.fail 0 2 2) (.fail 0 2 2)) (.fail 0 2 1) (.fail
  2 0 0) (.fail 2 0 0)) (.fail 0 2 0) (.fail 0 2 0)) (.fail 0 0 2) (.fail 0 0 2) (.fail 0 0 2))
  (.br4 (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 2 0) (.fail 0 2 0) (.br4 (.fail 0 2 1) (.fail 0 2
  1) (.br4 (.fail 0 2 2) (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 0 2 3) .leaf .leaf) (.br4 (.fail 0
  2 3) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 0)) (.br4 (.fail 0 2 1) (.fail 0 2 1)
  (.br4 (.fail 0 2 2) (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 0 2 3) (.fail 2 0 2) .leaf) (.br4
  (.fail 0 2 3) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 0 2))) (.fail 2 0 0))) (.fail 0 0 2)) (.br4
  (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 2 0) (.fail 0 2 0) (.br4 (.fail 0 2 1) (.fail 0 2 1)
  (.br4 (.fail 2 2 0) (.fail 2 2 0) (.br4 (.fail 0 2 2) (.fail 0 2 2) .leaf (.fail 0 2 2)) (.br4
  (.fail 0 2 2) (.fail 0 2 2) (.fail 0 2 2) (.fail 2 2 2))) (.fail 2 0 0)) (.br4 (.fail 0 2 1)
  (.fail 0 2 1) (.br4 (.br4 (.fail 0 2 2) .leaf (.fail 0 2 2) (.fail 0 2 2)) (.br4 .leaf (.fail 0 2
  2) (.fail 0 2 2) (.fail 0 2 2)) (.fail 2 0 3) (.fail 2 0 3)) (.fail 2 0 0))) (.fail 0 0 2))))
  (.fail 0 0 0)) (.br2 (.fail 0 0 0) (.br2 (.fail 0 0 1) (.br4 (.br4 (.fail 0 0 2) (.br4 (.br4
  (.fail 2 0 0) (.br4 (.fail 0 2 2) (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 0 2 3) .leaf .leaf)
  (.br4 (.fail 0 2 3) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1)) (.br4
  (.fail 2 0 0) (.br4 (.fail 0 2 2) (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 0 2 3) .leaf .leaf)
  (.br4 (.fail 0 2 3) (.fail 0 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 0 2 1) (.fail 0 2 1))
  (.fail 0 2 0) (.fail 0 2 0)) (.fail 0 0 2) (.fail 0 0 2)) (.br4 (.fail 0 0 2) (.br4 (.br4 (.fail 2
  0 0) (.br4 (.fail 2 2 0) (.fail 2 2 0) (.br4 (.fail 2 3 0) (.fail 2 3 0) .leaf .leaf) (.br4 (.fail
  2 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 0) (.fail 2 0 0)) (.br4 (.fail 2 0
  0) (.br4 (.br4 .leaf .leaf (.fail 2 2 3) (.fail 2 2 3)) (.br4 .leaf .leaf (.fail 2 3 2) (.fail 2 2
  3)) (.br4 (.fail 2 2 3) .leaf .leaf .leaf) (.br4 (.fail 2 2 3) (.fail 2 2 3) (.fail 2 2 2) (.fail
  2 2 2))) (.fail 2 0 0) (.fail 2 0 0)) (.br4 (.fail 2 0 0) (.fail 2 0 0) (.br4 (.fail 2 0 2) (.fail
  2 0 2) (.br4 (.fail 2 0 3) (.fail 2 0 3) .leaf (.fail 2 0 3)) (.fail 2 0 2)) (.fail 2 0 0)) (.br4
  (.fail 2 0 0) (.fail 2 0 0) (.fail 2 0 1) (.fail 2 0 0))) (.fail 0 0 2) (.fail 0 0 2)) (.br4
  (.fail 0 0 2) (.fail 0 0 2) (.br4 (.fail 0 2 0) (.br4 (.fail 0 2 1) (.br4 (.fail 0 2 2) (.fail 2 0
  2) (.br4 (.fail 0 2 3) (.fail 2 0 3) (.fail 2 0 3) .leaf) (.fail 2 0 2)) (.fail 2 0 0) (.fail 2 0
  0)) (.br4 (.fail 0 2 1) (.fail 2 0 0) (.br4 (.fail 0 2 2) (.br4 (.fail 0 2 3) (.fail 2 2 3) (.fail
  2 2 3) (.fail 2 3 2)) (.br4 (.fail 0 2 3) (.fail 2 2 3) .leaf .leaf) (.br4 (.fail 0 2 3) .leaf
  (.fail 2 2 2) (.fail 2 2 2))) (.fail 2 0 0)) (.br4 (.fail 0 2 1) (.fail 2 0 0) (.fail 2 0 1)
  (.fail 2 0 0))) (.fail 0 0 2)) (.br4 (.fail 0 0 2) (.fail 0 0 2) (.fail 0 1 2) (.fail 0 0 2)))))))

private theorem certTreeA_valid :
    certTreeA.check lookupANat 8 0 [] = true ∧ certTreeA.count = 48 := by
  decide

private theorem certTreeB_valid :
    certTreeB.check lookupBNat 10 4 [] = true ∧ certTreeB.count = 132 := by
  decide

/-- Section 23 (exact four-letter associative-table separation, kernel-verified):
Both `invA = (1,0,3,2)` and `invB = (0,1,3,2)` admit `65,536` invariant binary tables,
yet requiring associativity yields exactly `48` tables for `invA` and `132` for `invB`. -/
theorem four_letter_associative_counts :
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M ∧ IsAssocTable M} = 48 ∧
    Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsAssocTable M} = 132 := by
  constructor
  · have hcard :
        Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invA M ∧ IsAssocTable M} =
        Fintype.card {v : Fin 8 → Fin 4 // IsAssocTable (decodeA v)} := by
      refine Fintype.card_congr
        { toFun := fun M => ⟨encodeA M.1, by
            have := decodeA_encodeA M.2.1; rw [this]; exact M.2.2⟩
          invFun := fun v => ⟨decodeA v.1, decodeA_equiv v.1, v.2⟩
          left_inv := fun M => Subtype.ext (decodeA_encodeA M.2.1)
          right_inv := fun v => Subtype.ext (encodeA_decodeA v.1) }
    rw [hcard]
    have hlen : (certTreeA.leaves []).length = 48 := by
      rw [CertTree.leaves_length]; exact certTreeA_valid.2
    rw [← hlen, ← List.toFinset_card_of_nodup (CertTree.leaves_nodup [] certTreeA), Fintype.card_subtype]
    refine Finset.card_bij (fun v _ => (List.finRange 8).map (fun r => (v r).val)) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      rw [List.mem_toFinset]
      exact CertTree.leaves_complete lookupANat 8 0 v (decodeA v) hv.2
        (fun _ hi => by omega) (fun k hk i j => lookupANat_prefix hk i j)
        certTreeA 0 (by omega) certTreeA_valid.1
    · intro v1 _ v2 _ heq
      funext r
      have hget := congrArg (fun l => nth4 l r.val) heq
      rw [nth4_eq_getElem _ _ (by simp), nth4_eq_getElem _ _ (by simp)] at hget
      simp only [List.getElem_map, List.getElem_finRange] at hget
      exact Fin.ext hget
    · intro a ha
      rw [List.mem_toFinset] at ha
      rcases CertTree.leaves_sound lookupANat 8 0 (by decide) [] certTreeA certTreeA_valid.1 a ha with
        ⟨hlen8, _, hlt4, hass⟩
      refine ⟨listToVec8Nat a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, assoc_of_isFullAssocA hlt4 hass⟩, ?_⟩
      apply List.ext_getElem
      · simp [hlen8]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, listToVec8Nat]
        have hi8 : i < 8 := by omega
        rw [Nat.mod_eq_of_lt (hlt4 i hi8), nth4_eq_getElem a i hi2]
  · have hcard :
        Fintype.card {M : Fin 4 → Fin 4 → Fin 4 // IsEquivTable invB M ∧ IsAssocTable M} =
        Fintype.card {w : (Fin 4 → Fin 2) × (Fin 6 → Fin 4) // IsAssocTable (decodeB w)} := by
      refine Fintype.card_congr
        { toFun := fun M => ⟨equivTableBEquiv ⟨M.1, M.2.1⟩, by
            have h := equivTableBEquiv.left_inv ⟨M.1, M.2.1⟩
            have h1 : decodeB (equivTableBEquiv ⟨M.1, M.2.1⟩) = M.1 := congrArg Subtype.val h
            rw [h1]; exact M.2.2⟩
          invFun := fun w => ⟨decodeB w.1, decodeB_equiv w.1, w.2⟩
          left_inv := fun M => by
            have h := equivTableBEquiv.left_inv ⟨M.1, M.2.1⟩
            have h1 : decodeB (equivTableBEquiv ⟨M.1, M.2.1⟩) = M.1 := congrArg Subtype.val h
            exact Subtype.ext h1
          right_inv := fun w => Subtype.ext (equivTableBEquiv.right_inv w.1) }
    rw [hcard]
    have hlen : (certTreeB.leaves []).length = 132 := by
      rw [CertTree.leaves_length]; exact certTreeB_valid.2
    rw [← hlen, ← List.toFinset_card_of_nodup (CertTree.leaves_nodup [] certTreeB), Fintype.card_subtype]
    refine Finset.card_bij (fun w _ => (List.finRange 10).map (fun r => (packB w r).val)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [List.mem_toFinset]
      refine CertTree.leaves_complete lookupBNat 10 4 (packB w) (decodeB w) hw.2 ?_
        (fun k hk i j => lookupBNat_prefix hk i j)
        certTreeB 0 (by omega) certTreeB_valid.1
      intro i hi _
      interval_cases i <;> simp only [packB] <;> exact (w.1 _).isLt
    · intro w1 _ w2 _ heq
      have hget : ∀ i : Fin 10, (packB w1 i).val = (packB w2 i).val := by
        intro i
        have hg := congrArg (fun l => nth4 l i.val) heq
        rw [nth4_eq_getElem _ _ (by simp), nth4_eq_getElem _ _ (by simp)] at hg
        simpa [List.getElem_map, List.getElem_finRange] using hg
      apply Prod.ext
      · funext r
        fin_cases r
        · exact Fin.ext (by simpa [packB] using hget 0)
        · exact Fin.ext (by simpa [packB] using hget 1)
        · exact Fin.ext (by simpa [packB] using hget 2)
        · exact Fin.ext (by simpa [packB] using hget 3)
      · funext r
        fin_cases r
        · exact Fin.ext (by simpa [packB] using hget 4)
        · exact Fin.ext (by simpa [packB] using hget 5)
        · exact Fin.ext (by simpa [packB] using hget 6)
        · exact Fin.ext (by simpa [packB] using hget 7)
        · exact Fin.ext (by simpa [packB] using hget 8)
        · exact Fin.ext (by simpa [packB] using hget 9)
    · intro a ha
      rw [List.mem_toFinset] at ha
      rcases CertTree.leaves_sound lookupBNat 10 4 (by decide) [] certTreeB certTreeB_valid.1 a ha with
        ⟨hlen10, hlt2, hlt4, hass⟩
      refine ⟨unpackBNat a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, assoc_of_isFullAssocB hlt2 hlt4 hass⟩, ?_⟩
      apply List.ext_getElem
      · simp [hlen10]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange]
        have hi10 : i < 10 := by simpa using hi1
        interval_cases i
        all_goals
          change (packB (unpackBNat a) ⟨_, _⟩).val = a[_]
          simp only [packB, unpackBNat, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
          first
          | (rw [Nat.mod_eq_of_lt (hlt2 _ (by decide)), nth4_eq_getElem a _ (by omega)]; try rfl)
          | (rw [Nat.mod_eq_of_lt (hlt4 _ (by decide)), nth4_eq_getElem a _ (by omega)]; try rfl)

/-! ## §24: Self-consistency of cyclic Burnside counts -/

/-- Proposition 24.1 (self-consistency singles out ordinary cardinality):
If a cycle count `ν : Nat → Nat` satisfies `ν(j) ∈ {0, j}` for every `j ≥ 1`, and the
self-consistency equation `ν(L_1(C_j)) = ν(j)^ν(j)` holds alongside the lower bound
`j ≤ ν(L_1(C_j))` (coming from the `j` fixed translations on `C_j`), then `ν(j) = j`
for every `j ≥ 1`. -/
theorem burnside_count_self_consistency (ν νL1 : Nat → Nat)
    (h1 : ν 1 = 1)
    (hval : ∀ j ≥ 1, ν j = 0 ∨ ν j = j)
    (htrans : ∀ j ≥ 1, j ≤ νL1 j)
    (hself : ∀ j ≥ 1, νL1 j = (ν j) ^ (ν j)) :
    ∀ j ≥ 1, ν j = j := by
  intro j hj
  rcases hval j hj with h0 | hok
  · by_cases hj1 : j = 1
    · subst hj1; rw [h1] at h0; omega
    · have hge := htrans j hj
      rw [hself j hj, h0] at hge
      norm_num at hge
      omega
  · exact hok

end StupidQuestionsExperiments
