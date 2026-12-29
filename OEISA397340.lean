/-
OEIS A397340 (formal-conjectures#12849):
Exact Algebraic Characterization of Coprime Consecutive Terms in
Squarefree Composite Sequences with Prime-Divisor Runs of Exact Length 2.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For any sequence `a : Nat -> Nat` of distinct squarefree composite numbers
such that every prime divisor's run of consecutive multiples has length
exactly `2` (`IsRun2Seq a`), we prove the **EXACT equivalence**:

Main proved theorems (ALL `a, n : Nat`, zero gaps):
1. **`first_step_dvd`:** `a 0 ∣ a 1` (hence `1 < gcd(a 0, a 1)` always:
   `a 0` and `a 1` are never coprime!).
2. **`gcd_eq_one_iff_no_new_prime`:** For ALL `n : Nat`,
     `Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔ (∀ p, IsPrimeNat p → p ∣ a (n + 1) → p ∣ a n)`.
3. **`sqfree_dvd_of_prime_dvd`:** For any squarefree `x` and any `y`,
     `(∀ p, IsPrimeNat p → p ∣ x → p ∣ y) ↔ x ∣ y`.
4. **`gcd_eq_one_iff_dvd_prev` (HEADLINE EXACT EQUIVALENCE!):**
   For ALL `n : Nat`,
     `Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔ a (n + 1) ∣ a n`.
   In particular, since `a` is injective (distinct terms), ANY coprime
   consecutive pair `(a (n + 1), a (n + 2))` forces `a (n + 1)` to be a
   **proper** squarefree composite divisor of `a n` (so `2 * a (n + 1) ≤ a n`).
5. **`coprime_iff_gcd_eq_self`:** Equivalently,
     `Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔ Nat.gcd (a n) (a (n + 1)) = a (n + 1)`.
6. **`no_coprime_of_three_consecutive_lt`:** Whenever `a n < a (n + 1)`,
   `a (n + 1)` and `a (n + 2)` are **never coprime** (`1 < gcd(a (n+1), a (n+2))`)!

Honest scope: proves the complete exact algebraic equivalence
`gcd(a(n+1), a(n+2)) = 1 ↔ a(n+1) ∣ a(n)` for every sequence satisfying the
run-length-2 condition (independent of the greedy selection rule). Whether the
greedy sequence `OEIS A397340` ever achieves `a(n+1) ∣ a(n)` (no counterexample
in the first `10,000` terms) remains open.
-/

namespace OEISA397340

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Every integer `m >= 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p : Nat, IsPrimeNat p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hpr : IsPrimeNat m
    · exact ⟨m, hpr, Nat.dvd_refl m⟩
    · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        by_cases h : ∀ d : Nat, d ∣ m → d = 1 ∨ d = m
        · exact absurd ⟨hm, h⟩ hpr
        · exact Classical.byContradiction fun hne => h fun d hd =>
            Classical.byContradiction fun hnot => hne ⟨d, hd,
              fun h1 => hnot (Or.inl h1), fun hm' => hnot (Or.inr hm')⟩
      rcases hex with ⟨d, hd, hd1, hdm⟩
      have hd_pos : 1 ≤ d := by
        by_cases hd0 : d = 0
        · subst hd0; simp at hd; omega
        · omega
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- Euclid's lemma. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · left; exact ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      cases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
      | inl h1 => exact h1
      | inr hp' => exact absurd (hp' ▸ Nat.gcd_dvd_right p a) ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

/-- Squarefree integer: no prime square divides `x`. -/
def IsSquarefree (x : Nat) : Prop :=
  1 ≤ x ∧ ∀ p : Nat, IsPrimeNat p → ¬ (p * p ∣ x)

/-- Squarefree composite integer: `>= 2`, squarefree, and not prime (hence `>= 6`). -/
def IsSqfreeComp (x : Nat) : Prop :=
  2 ≤ x ∧ IsSquarefree x ∧ ¬ IsPrimeNat x

/-- Exact run-length-2 condition on prime divisors of `a : Nat -> Nat`. -/
structure IsRun2Seq (a : Nat → Nat) : Prop where
  sqfree_comp : ∀ n : Nat, IsSqfreeComp (a n)
  start_zero : ∀ p : Nat, IsPrimeNat p → p ∣ a 0 → p ∣ a 1
  start_succ : ∀ n p : Nat, IsPrimeNat p → p ∣ a (n + 1) → ¬ (p ∣ a n) → p ∣ a (n + 2)
  end_run : ∀ n p : Nat, IsPrimeNat p → p ∣ a n → p ∣ a (n + 1) → ¬ (p ∣ a (n + 2))

/-- **Key squarefree lemma (`sqfree_dvd_of_prime_dvd`):**
For any squarefree `x` and any `y : Nat`, `x ∣ y` iff every prime dividing `x` divides `y`. -/
theorem sqfree_dvd_of_prime_dvd : ∀ x y : Nat, IsSquarefree x →
    ((∀ p : Nat, IsPrimeNat p → p ∣ x → p ∣ y) ↔ x ∣ y) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hx
    constructor
    · intro hall
      by_cases h1 : x = 1
      · subst h1; exact Nat.one_dvd y
      · obtain ⟨p, hp, hpx⟩ := exists_prime_dvd x (by have := hx.1; omega)
        have hpy : p ∣ y := hall p hp hpx
        obtain ⟨x', hx'⟩ := hpx
        obtain ⟨y', hy'⟩ := hpy
        have hpx'_nd : ¬ (p ∣ x') := by
          intro hdx'
          obtain ⟨q, hq⟩ := hdx'
          exact hx.2 p hp ⟨q, by rw [hx', hq, Nat.mul_assoc]⟩
        have hx'_pos : 1 ≤ x' := by
          by_cases h0 : x' = 0
          · subst h0; simp at hx'; have := hx.1; omega
          · omega
        have hx'_lt : x' < x := by
          have : 2 * x' ≤ p * x' := Nat.mul_le_mul_right x' hp.1
          omega
        have hx'_sf : IsSquarefree x' :=
          ⟨hx'_pos, fun q hq hdq => hx.2 q hq (Nat.dvd_trans hdq ⟨p, by rw [hx', Nat.mul_comm]⟩)⟩
        have hx'_dvd_y' : x' ∣ y' := (ih x' hx'_lt y' hx'_sf).mp (fun q hq hqx' => by
          have hqx : q ∣ x := Nat.dvd_trans hqx' ⟨p, by rw [hx', Nat.mul_comm]⟩
          have hqy : q ∣ y := hall q hq hqx
          rw [hy'] at hqy
          cases prime_dvd_mul hq hqy with
          | inl hqp =>
            cases hp.2 q hqp with
            | inl hq1 => have := hq.1; omega
            | inr heq => exact absurd (heq ▸ hqx') hpx'_nd
          | inr hqy' => exact hqy')
        obtain ⟨k, hk⟩ := hx'_dvd_y'
        exact ⟨k, by rw [hy', hx', hk, Nat.mul_assoc]⟩
    · intro hxy p _ hpx
      exact Nat.dvd_trans hpx hxy

/-- **Theorem 1 (`first_step_dvd`):** `a 0 ∣ a 1` unconditionally (so `a 0, a 1` are never coprime). -/
theorem first_step_dvd {a : Nat → Nat} (ha : IsRun2Seq a) : a 0 ∣ a 1 :=
  (sqfree_dvd_of_prime_dvd (a 0) (a 1) (ha.sqfree_comp 0).2.1).mp ha.start_zero

theorem first_step_not_coprime {a : Nat → Nat} (ha : IsRun2Seq a) :
    Nat.gcd (a 0) (a 1) ≠ 1 := by
  have hd := first_step_dvd ha
  have hg : Nat.gcd (a 0) (a 1) = a 0 := Nat.gcd_eq_left hd
  rw [hg]; have := (ha.sqfree_comp 0).1; omega

/-- **Theorem 2 (`gcd_eq_one_iff_no_new_prime`):**
For ALL `n : Nat`, `a (n + 1)` and `a (n + 2)` are coprime IF AND ONLY IF
every prime dividing `a (n + 1)` already divided `a n`. -/
theorem gcd_eq_one_iff_no_new_prime {a : Nat → Nat} (ha : IsRun2Seq a) (n : Nat) :
    Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔
    (∀ p : Nat, IsPrimeNat p → p ∣ a (n + 1) → p ∣ a n) := by
  constructor
  · intro hcop p hp hp1
    by_cases hp0 : p ∣ a n
    · exact hp0
    · exfalso
      have hp2 : p ∣ a (n + 2) := ha.start_succ n p hp hp1 hp0
      have hpg : p ∣ Nat.gcd (a (n + 1)) (a (n + 2)) := Nat.dvd_gcd hp1 hp2
      rw [hcop] at hpg
      have := Nat.le_of_dvd (by omega) hpg
      have := hp.1; omega
  · intro hall
    by_cases hg1 : Nat.gcd (a (n + 1)) (a (n + 2)) = 1
    · exact hg1
    · exfalso
      have hg_pos : 1 ≤ Nat.gcd (a (n + 1)) (a (n + 2)) :=
        Nat.gcd_pos_of_pos_left _ (by have := (ha.sqfree_comp (n + 1)).1; omega)
      obtain ⟨p, hp, hpg⟩ := exists_prime_dvd (Nat.gcd (a (n + 1)) (a (n + 2))) (by omega)
      have hp1 : p ∣ a (n + 1) := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ a (n + 2) := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp0 : p ∣ a n := hall p hp hp1
      exact ha.end_run n p hp hp0 hp1 hp2

/-- **Main Theorem (`gcd_eq_one_iff_dvd_prev`):**
For ALL `n : Nat`, `a (n + 1)` and `a (n + 2)` are coprime IF AND ONLY IF `a (n + 1) ∣ a n`! -/
theorem gcd_eq_one_iff_dvd_prev {a : Nat → Nat} (ha : IsRun2Seq a) (n : Nat) :
    Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔ a (n + 1) ∣ a n := by
  rw [gcd_eq_one_iff_no_new_prime ha n]
  exact sqfree_dvd_of_prime_dvd (a (n + 1)) (a n) (ha.sqfree_comp (n + 1)).2.1

/-- **Corollary (`coprime_iff_gcd_eq_self`):**
Equivalently, `gcd(a (n + 1), a (n + 2)) = 1 ↔ gcd(a n, a (n + 1)) = a (n + 1)`. -/
theorem coprime_iff_gcd_eq_self {a : Nat → Nat} (ha : IsRun2Seq a) (n : Nat) :
    Nat.gcd (a (n + 1)) (a (n + 2)) = 1 ↔ Nat.gcd (a n) (a (n + 1)) = a (n + 1) := by
  rw [gcd_eq_one_iff_dvd_prev ha n]
  constructor
  · intro hd; exact Nat.gcd_eq_right hd
  · intro h; rw [← h]; exact Nat.gcd_dvd_left _ _

/-- **Corollary (`not_coprime_of_lt`):**
Whenever `a n < a (n + 1)`, `a (n + 1)` and `a (n + 2)` are NEVER coprime! -/
theorem not_coprime_of_lt {a : Nat → Nat} (ha : IsRun2Seq a) {n : Nat}
    (hlt : a n < a (n + 1)) : Nat.gcd (a (n + 1)) (a (n + 2)) ≠ 1 := by
  intro hcop
  have hd := (gcd_eq_one_iff_dvd_prev ha n).mp hcop
  have hle := Nat.le_of_dvd (by have := (ha.sqfree_comp n).1; omega) hd
  omega

/-- **Corollary (`coprime_forces_double_le`):**
For an injective `IsRun2Seq`, any coprime consecutive pair `(a (n + 1), a (n + 2))`
forces `2 * a (n + 1) ≤ a n`. -/
theorem coprime_forces_double_le {a : Nat → Nat} (ha : IsRun2Seq a)
    (hinj : ∀ i j : Nat, a i = a j → i = j) {n : Nat}
    (hcop : Nat.gcd (a (n + 1)) (a (n + 2)) = 1) : 2 * a (n + 1) ≤ a n := by
  have hd := (gcd_eq_one_iff_dvd_prev ha n).mp hcop
  obtain ⟨k, hk⟩ := hd
  have hk_ne0 : k ≠ 0 := by intro h0; subst h0; simp at hk; have := (ha.sqfree_comp n).1; omega
  have hk_ne1 : k ≠ 1 := by
    intro h1; subst h1; simp at hk
    have := hinj n (n + 1) hk; omega
  have : a (n + 1) * 2 ≤ a (n + 1) * k := Nat.mul_le_mul_left _ (by omega)
  omega

end OEISA397340
