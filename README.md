> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a397340-lean

Standalone zero-import Lean `4.37.1` proof of the exact algebraic equivalence characterizing coprime consecutive terms in [OEIS A397340](https://oeis.org/A397340) ([google-deepmind/formal-conjectures#12849](https://github.com/google-deepmind/formal-conjectures/pull/12849)):

> For any sequence `a : Nat -> Nat` of squarefree composite numbers such that every prime divisor's run of consecutive multiples has length exactly `2` (`IsRun2Seq a`), consecutive terms `a(n + 1)` and `a(n + 2)` are coprime **if and only if** `a(n + 1) | a(n)`.

## Proved theorems (ALL `a, n : Nat`, zero gaps)

1. **`first_step_dvd` & `first_step_not_coprime`:** `a 0 | a 1`, so `gcd(a 0, a 1) != 1`.
2. **`sqfree_dvd_of_prime_dvd`:** For any squarefree `x` and any `y`, `x | y` iff every prime dividing `x` divides `y`.
3. **`gcd_eq_one_iff_no_new_prime`:** `gcd(a (n + 1), a (n + 2)) = 1 <-> (forall p prime, p | a (n + 1) -> p | a n)`.
4. **`gcd_eq_one_iff_dvd_prev`:** `gcd(a (n + 1), a (n + 2)) = 1 <-> a (n + 1) | a n`.
5. **`coprime_iff_gcd_eq_self`:** `gcd(a (n + 1), a (n + 2)) = 1 <-> gcd(a n, a (n + 1)) = a (n + 1)`.
6. **`not_coprime_of_lt`:** Whenever `a n < a (n + 1)`, `a (n + 1)` and `a (n + 2)` are never coprime (`gcd(a (n + 1), a (n + 2)) != 1`).
7. **`coprime_forces_double_le`:** For an injective `IsRun2Seq`, any coprime consecutive pair `(a (n + 1), a (n + 2))` forces `2 * a (n + 1) <= a n`.

## Honest scope

- **Proved:** Complete exact algebraic equivalence `gcd(a(n+1), a(n+2)) = 1 <-> a(n+1) | a(n)` for every sequence satisfying the run-length-2 condition (independent of the greedy rule).
- **Open:** Whether the greedy sequence `OEIS A397340` ever achieves `a(n + 1) | a(n)` (no hit in the first `10,000` terms) remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA397340.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms` on all `10/10` exported theorems/lemmas: strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
