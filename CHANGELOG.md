# Changelog

## 2026-12-29T14:38:00Z

- Initial release of `oeis-a397340-lean`.
- Added `OEISA397340.lean` (`216` lines, `10,118` bytes, SHA256 `9ed8c7622e8136387f6bb06f3059761b75f52a7c36c2a9e06bc89364c112b4db`): standalone zero-import Lean `4.37.1` proof of the exact equivalence `gcd(a(n+1), a(n+2)) = 1 <-> a(n+1) | a(n)` for OEIS A397340 (`formal-conjectures#12849`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all `10/10` exported theorems/lemmas strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
